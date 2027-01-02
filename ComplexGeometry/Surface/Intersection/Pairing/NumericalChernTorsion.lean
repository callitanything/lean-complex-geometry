module

import ComplexGeometry.Surface.Intersection.Pairing.ChernPairing
import ComplexGeometry.LineBundle.Chern.Lifting
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection

/-!
# Numerical triviality and torsion of a first Chern class
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open ANNS.AlgebraicTopology Module Singular TauCeti

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  (d : finrank ℂ E = 2)
  [ConnectedSpace X] {ι : Type*} (L : LineCocycle E X ι)

/-- Every integral test class is available when the second structure
cohomology vanishes. It suffices to test lines indexed by points. -/
theorem exists_nsmul_firstChern_eq_zero_of_intersection_zero
    (h₂ : Subsingleton (holomorphicCohomology E X 2))
    (hL : ∀ K : LineCocycle E X X, L.intersectionNumber d K = 0) :
    ∃ n : ℕ, 0 < n ∧ n • L.firstChern = 0 := by
  let e := surfaceIntegralDuality X d
  have h : e L.firstChern ∈ LinearMap.ker (surfacePairing X d) := by
    apply LinearMap.mem_ker.mpr
    ext x
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨K,rfl⟩ := surjective_firstChern E X h₂ a
    exact (L.intersectionNumber_eq_surfacePairing d K).symm.trans (hL K)
  rw [ker_surfacePairing] at h
  obtain ⟨m,hm⟩ := h
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mp
  apply isOfFinAddOrder_iff_zsmul_eq_zero.mpr
  refine ⟨m.val,?_,?_⟩
  · exact nonZeroDivisors.coe_ne_zero m
  · apply e.injective
    rw [map_zsmul,map_zero]
    exact (int_smul_eq_zsmul inferInstance m.val (e L.firstChern)).symm.trans hm

theorem intersection_zero_of_nsmul_firstChern_eq_zero {n : ℕ}
    (hn : 0 < n) (h : n • L.firstChern = 0) {κ : Type*} (K : LineCocycle E X κ) :
    L.intersectionNumber d K = 0 := by
  have hz : (n : ℤ) * L.intersectionNumber d K = 0 := by
    rw [L.intersectionNumber_eq_surfacePairing,← nsmul_eq_mul,← LinearMap.smul_apply,
      ← map_nsmul,← map_nsmul,h,map_zero,map_zero,LinearMap.zero_apply]
  exact (mul_eq_zero.mp hz).resolve_left (by omega)

end ComplexGeometry.LineCocycle
