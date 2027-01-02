module

public import ComplexGeometry.Divisor.Weight.WeightedOrder

/-!
# Zeros of a section presented by components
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

theorem Presents.ne_zero_iff (hu : Presents L s m u) (x : M) :
    u.val x ≠ 0 ↔ ∀ j, m j ≠ 0 → (s j).val x ≠ 0 := by
  classical
  obtain ⟨e, he⟩ := hu
  have hv := congrFun (congrArg Subtype.val he) x
  simp only [Iso.sectionsEquiv_apply, weightedSection_apply] at hv
  rw [← hv, mul_ne_zero_iff]
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies]
  constructor
  · intro h j hj
    exact (pow_ne_zero_iff hj).mp (h.2 j)
  · intro h
    refine ⟨e.ne_zero x, ?_⟩
    intro j
    by_cases hj : m j = 0
    · simp [hj]
    · exact pow_ne_zero _ (h j hj)

theorem Presents.ne_zero_of_ne_zero (hu : Presents L s m u) (hv : Presents L s a v)
    (hm : ∀ j, 0 < m j) {x : M} (hx : u.val x ≠ 0) :
    v.val x ≠ 0 := by
  apply (hv.ne_zero_iff x).mpr
  intro j hj
  exact (hu.ne_zero_iff x).mp hx j (hm j).ne'

theorem Presents.nowhere_zero_iff (hu : Presents L s m u) (ht : HasTransverseArcs L s) :
    (∀ x, u.val x ≠ 0) ↔ ∀ j, m j = 0 := by
  constructor
  · intro hn j
    obtain ⟨c, hc, hj, hother⟩ := ht j
    have hzero := (orderAlong_eq_zero hc).mpr (hn (c 0))
    rw [hu.orderAlong hc hj hother] at hzero
    exact_mod_cast hzero
  · intro hm x
    apply (hu.ne_zero_iff x).mpr
    intro j hj
    exact (hj (hm j)).elim

end ComplexGeometry.LineCocycle
