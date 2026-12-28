module

public import ComplexGeometry.Divisor.Weight.WeightedPower
public import ComplexGeometry.LineBundle.Section.ScalarSection
public import ComplexGeometry.LineBundle.Section.Trivial

/-!
# Retaining component weights when multiplying by a frame
-/

public section

open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M J κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [Fintype J] {ι : J → Type*}
  {L : ∀ j, LineCocycle E M (ι j)} {s : ∀ j, (L j).sections}
  {m a : J → ℕ} {A : LineCocycle E M κ} {u : A.sections}
  {ν : Type*} {N : LineCocycle E M ν} {v : N.sections}

theorem Presents.pow_smul_frame {T : HolomorphicFunction E M}
    (hT : Presents L s m (scalarSection T)) (hu : ∀ x, u.val x ≠ 0) (r : ℕ) :
    Presents L s (fun j ↦ r * m j) ((T ^ r) • u) := by
  obtain ⟨e, he⟩ := hT.pow r
  let q : ((trivial E M).power r).Iso (trivial E M) := isoOfFactorEq _ _ (by
    intro x
    filter_upwards [] with y
    simp [power, trivial])
  let v : (trivial E M).Iso A := ⟨A.sectionsEquivHom u, hu⟩
  refine ⟨e.trans (q.trans v), ?_⟩
  apply Subtype.ext
  funext x
  have hh := congrFun (congrArg Subtype.val he) x
  simp only [Iso.sectionsEquiv_apply, powSection_apply, scalarSection_apply] at hh
  change (v.hom.val x * q.hom.val x * e.hom.val x) *
    (weightedSection L s (fun j ↦ r * m j)).val x = T x ^ r * u.val x
  have hq : q.hom.val x = 1 := rfl
  change u.val x * q.hom.val x * e.hom.val x *
    (weightedSection L s (fun j ↦ r * m j)).val x = T x ^ r * u.val x
  rw [hq, mul_one, mul_assoc, hh]
  ring

end ComplexGeometry.LineCocycle
