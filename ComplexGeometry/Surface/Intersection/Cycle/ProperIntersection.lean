module

import ComplexGeometry.Surface.Intersection.Length.Euler
import ComplexGeometry.Surface.Adjunction.ArithmeticAdjunction
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection

/-!
# The local length formula for intersection with a compact divisor
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

namespace LineCocycle

variable {E X : Type} {ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] (h : finrank ℂ E = 2)
  {L : LineCocycle E X ι} {K : LineCocycle E X κ} {s : L.sections} {t : K.sections}
  (hs : Dense {x | s.val x ≠ 0}) (hf : (commonZeros s t).Finite)

include hs hf

/-- The cup pairing of the Euler classes equals the sum of the dimensions
of the local intersection algebras, including all component multiplicities. -/
theorem intersectionNumber_eq_sum_localIntersection :
    L.intersectionNumber h K = ∑ᶠ y : X, (localIntersection s t y : ℤ) := by
  let A := trivial E X
  rw [← moduleEulerChar_sub_eq_sum_localIntersection A hf h.ge,
    moduleEulerChar_divisorModule_eq_intersection h A hs,
    moduleEulerChar_divisorModule_eq_intersection h _ hs,
    intersectionNumber_homLine_left,intersectionNumber_comm h L K]
  ring

/-- If the first section is nonzero on a dense set and the common zero set is finite, intersection is the sum of local lengths over that set. -/
theorem intersectionNumber_eq_sum_commonZeros :
    L.intersectionNumber h K = ∑ y ∈ hf.toFinset, (localIntersection s t y : ℤ) := by
  rw [intersectionNumber_eq_sum_localIntersection h hs hf]
  apply finsum_eq_sum_of_support_subset
  intro y hy
  rw [Finset.mem_coe,Set.Finite.mem_toFinset]
  by_contra he
  exact hy (by simp [localIntersection_eq_zero s t y he])

/-- If the nonzero locus of `s` is dense and `s` and `t` have finitely many common zeros, the number
of common zeros is at most the intersection number. -/
theorem ncard_commonZeros_le_intersectionNumber :
    ((commonZeros s t).ncard : ℤ) ≤ L.intersectionNumber h K := by
  rw [intersectionNumber_eq_sum_commonZeros h hs hf,Set.ncard_eq_toFinset_card _ hf]
  have h₁ : ∀ y ∈ hf.toFinset, (1 : ℤ) ≤ localIntersection s t y := by
    intro y hy
    have := finiteDimensional_intersectionAlgebra y hf
    have hpos := (localIntersection_pos_iff s t y).mpr (hf.mem_toFinset.mp hy)
    omega
  simpa using Finset.sum_le_sum h₁

/-- If the nonzero locus of `s` is dense and `s` and `t` have finitely many common zeros, the
intersection number is nonnegative. -/
theorem intersectionNumber_nonneg : 0 ≤ L.intersectionNumber h K :=
  (Int.natCast_nonneg _).trans (ncard_commonZeros_le_intersectionNumber h hs hf)

/-- If the nonzero locus of `s` is dense and `s` and `t` have finitely many common zeros, the
intersection number vanishes exactly when there are no common zeros. -/
theorem intersectionNumber_eq_zero_iff :
    L.intersectionNumber h K = 0 ↔ commonZeros s t = ∅ := by
  constructor
  · intro he
    by_contra hh
    have hp := Set.ncard_pos (s := commonZeros s t) hf |>.mpr (Set.ne_empty_iff_nonempty.mp hh)
    have hb := ncard_commonZeros_le_intersectionNumber h hs hf
    omega
  · intro he
    rw [intersectionNumber_eq_sum_commonZeros h hs hf]
    exact Finset.sum_eq_zero (fun y hy ↦ (show y ∈ (∅ : Set X) from
      he ▸ hf.mem_toFinset.mp hy).elim)

/-- If the nonzero locus of `s` is dense and `s` and `t` have finitely many common zeros, the
intersection number is positive exactly when there is a common zero. -/
theorem intersectionNumber_pos_iff :
    0 < L.intersectionNumber h K ↔ (commonZeros s t).Nonempty := by
  rw [← Set.ne_empty_iff_nonempty, Ne,← intersectionNumber_eq_zero_iff h hs hf]
  have := intersectionNumber_nonneg h hs hf
  omega

end LineCocycle

end ComplexGeometry
