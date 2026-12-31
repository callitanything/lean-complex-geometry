module

public import ComplexGeometry.Surface.Intersection.Cycle.Basic

/-!
# Coefficients of a pushed forward zero-cycle
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {X Y : Type*} (p : Y → X) (D : Y →₀ ℤ) (x : X)

theorem mapDomain_eq_sum_fiber :
    D.mapDomain p x = ∑ᶠ y ∈ p ⁻¹' {x}, D y := by
  classical
  rw [Finsupp.mapDomain_apply,Finsupp.sum,finsum_mem_def,
    finsum_eq_sum_of_support_subset _ (s := D.support)]
  · apply Finset.sum_congr rfl
    intro y _
    rw [Finsupp.single_apply,Set.indicator_apply]
    simp [eq_comm]
  intro y hy
  rw [Function.mem_support,Set.indicator_apply] at hy
  by_cases he : y ∈ p ⁻¹' {x}
  · exact Finsupp.mem_support_iff.mpr (by simpa [he] using hy)
  simp [he] at hy

theorem mapDomain_nonneg (h : ∀ y, 0 ≤ D y) : 0 ≤ D.mapDomain p x := by
  classical
  rw [Finsupp.mapDomain_apply,Finsupp.sum]
  apply Finset.sum_nonneg
  intro y _
  rw [Finsupp.single_apply]
  split
  · exact h _
  · exact le_rfl

theorem mapDomain_eq_zero_iff (h : ∀ y, 0 ≤ D y) :
    D.mapDomain p x = 0 ↔ ∀ y, p y = x → D y = 0 := by
  classical
  rw [Finsupp.mapDomain_apply,Finsupp.sum]
  have hn (y : Y) (_ : y ∈ D.support) : 0 ≤ Finsupp.single (p y) (D y) x := by
    rw [Finsupp.single_apply]
    split
    · exact h _
    · exact le_rfl
  rw [Finset.sum_eq_zero_iff_of_nonneg hn]
  constructor
  · intro hh y hy
    by_contra he
    have hk := hh y (Finsupp.mem_support_iff.mpr he)
    rw [hy,Finsupp.single_eq_same] at hk
    exact he hk
  · intro hh y _
    rw [Finsupp.single_apply]
    split
    · rename_i hy
      exact hh y hy.symm
    · rfl

namespace LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {s : L.sections} {t : K.sections}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
  [T1Space M]

theorem mapDomain_intersectionCycle_eq_zero_iff
    (hf : (commonZeros s t).Finite) (q : M → X) (a : X) :
    (intersectionCycle hf).mapDomain q a = 0 ↔ ∀ y, q y = a → y ∉ commonZeros s t := by
  rw [mapDomain_eq_zero_iff _ _ _ (intersectionCycle_nonneg hf)]
  simp only [← Finsupp.notMem_support_iff,support_intersectionCycle,Set.Finite.mem_toFinset]

end LineCocycle

end ComplexGeometry
