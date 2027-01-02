module

import ComplexGeometry.Algebra.LocalRing.ConductorTest
import ComplexGeometry.Curve.Germ.ParameterKernel
public import ComplexGeometry.Curve.Germ.CurveGermParameter

/-!
# A bound for the conductor on every branch
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

namespace holomorphicGerms

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {ι A : Type*} (y : ι → B) [CommRing A] [Algebra ℂ A]
  (f : A →ₐ[ℂ] (∀ j, holomorphicGerms ℂ (y j)))

variable [FiniteDimensional ℂ ((∀ j, ↥(holomorphicGerms ℂ (y j))) ⧸ LinearMap.range f.toLinearMap)]

/-- The codimension of the subalgebra bounds the jet order needed for
extension from an arbitrary finite family of smooth curve germs. -/
theorem mem_range_of_parameter_pow_dvd [Finite ι] (d : ℕ)
    (hd : let n := finrank ℂ ((∀ j, ↥(holomorphicGerms ℂ (y j))) ⧸ LinearMap.range f.toLinearMap)
          n + n * n ≤ d)
    (v : ∀ j, holomorphicGerms ℂ (y j))
    (hv : ∀ j, parameter (y j) ^ d ∣ v j) : v ∈ Set.range f := by
  classical
  let := Fintype.ofFinite ι
  let Q := ((∀ j, ↥(holomorphicGerms ℂ (y j))) ⧸ LinearMap.range f.toLinearMap)
  obtain ⟨t,ht⟩ := exists_conductorTest f
  have he : finrank ℂ (Q × (Q →ₗ[ℂ] Q)) ≤ d := by
    rw [finrank_prod, finrank_linearMap]
    exact hd
  have h (j : ι) : Pi.single j (v j) ∈ LinearMap.range f.toLinearMap := by
    let a := LinearMap.single ℂ (fun i ↦ ↥(holomorphicGerms ℂ (y i))) j
    obtain ⟨u,hu,hdv⟩ := exists_dvd_parameter_pow_of_finrank_le (t.comp a) d he
    obtain ⟨w,hw⟩ := hdv.trans (hv j)
    change t (Pi.single j u) = 0 at hu
    rw [hw,Pi.single_mul]
    exact (ht _).mp hu (Pi.single j w)
  exact (Finset.univ_sum_single v) ▸
    (Submodule.sum_mem (LinearMap.range f.toLinearMap) fun j _ ↦ h j)

end holomorphicGerms

end ComplexGeometry
