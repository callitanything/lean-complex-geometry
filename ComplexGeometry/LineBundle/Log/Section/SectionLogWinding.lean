module

public import ComplexGeometry.LineBundle.Log.Section.SectionLogClass
import ComplexGeometry.Topology.Winding.Transition
public import ComplexGeometry.Topology.Winding.Period

/-!
# Section classes and winding in one trivialization

The inverse image cover can have arbitrarily many members. On one
transition patch the branches in its frame compute the pullback of
the integral class on every first homology class.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.LogAtlas.SectionLogs

open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable {c : L.LogAtlas} {s : M → ℂ} {V : Opens M} (a : c.SectionLogs s V)

open Singular ANNS.LineClass

variable (k : M)

/-- A logarithm of the section in the frame at the fixed index. -/
def branch (i : V) (x : M) : ℂ := c.log k i.val x + a.log i x

theorem continuousOn_branch (i : V) :
    ContinuousOn (a.branch k i) ((c.U k : Set M) ∩ ↑(a.U i)) := by
  have hs : (↑(c.U k) ∩ ↑(a.U i) : Set M) ⊆ (↑(c.U k) ∩ ↑(c.U i.val)) :=
    fun x hx ↦ ⟨hx.1, (a.le i hx.2).2⟩
  exact ((c.regular k i.val).continuousOn.mono hs).add
    ((a.regular i).continuousOn.mono Set.inter_subset_right)

theorem exp_branch (i : V) (x : M) (h : x ∈ c.U k) (hi : x ∈ a.U i) :
    (Exp (a.branch k i x)).val = L.coeff s (L.indexAt k) x := by
  rw [branch, ANNS.LineClass.exp_add]
  change (Exp (c.log k i.val x)).val * (Exp (a.log i x)).val = _
  rw [c.exp k i.val x h (a.le i hi).2, a.exp i x hi]
  exact (L.coeff_change s (c.le i.val (a.le i hi).2) (c.le k h)).symm

theorem branch_sub {i j : V} {x : M} (h : x ∈ c.U k) (hi : x ∈ a.U i) (hj : x ∈ a.U j) :
    a.branch k j x - a.branch k i x = (a.jump i j x : ℂ) := by
  rw [a.cast_jump hi hj]
  unfold branch
  have hh := c.add k i.val j.val x h (a.le i hi).2 (a.le j hj).2
  linear_combination -hh

/-- The period homomorphism of the integral class on the nonzero locus. -/
def periods : FirstHomology V →ₗ[ℤ] ℤ := evalSingular V ℤ 1 a.singularClass

variable {X : Type} [TopologicalSpace X] (g : C(X, V)) (hg : ∀ x, (g x).val ∈ c.U k)
  (f : C(X, ℂ)) (he : ∀ x, f x = L.coeff s (L.indexAt k) (g x).val)

include a hg he

theorem coeff_ne_zero (x : X) : f x ≠ 0 := by
  rw [he x, ← a.exp_branch k (g x) (g x).val (hg x) (a.mem (g x))]
  exact Units.ne_zero _

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1000000 in
theorem periods_map (u : FirstHomology X) :
    a.periods (FirstHomology.map g u) =
      -Winding.periods f (a.coeff_ne_zero k g hg f he) u := by
  unfold periods singularClass
  apply Winding.evalSingular_of_logarithms (X := X) (Y := V) a.iSup_cover a.cochain a.closed g f
    (a.coeff_ne_zero k g hg f he) (fun i x ↦ a.branch k i (g x).val) _ _ _ u
  · intro i
    apply (a.continuousOn_branch k i).comp (continuous_subtypeVal.comp g.continuous).continuousOn
    intro x hx
    exact ⟨hg x, hx⟩
  · intro i x hx
    exact (a.exp_branch k i (g x).val (hg x) hx).trans (he x).symm
  · intro t x hx
    exact a.branch_sub k (hg x) (hx 0) (hx 1)

theorem periods_hurewicz {x : X} (p : Path x x) :
    a.periods (FirstHomology.map g (hurewicz x (.of (.mk p))).toAdd) =
      -Winding.turn (f ∘ p) := by
  rw [a.periods_map k g hg f he]
  rw [Winding.periods_hurewicz]

end ComplexGeometry.LineCocycle.LogAtlas.SectionLogs
