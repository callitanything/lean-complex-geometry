module
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
public import ComplexGeometry.Curve.Sphere.Charts

/-! # Local multiplicities in the two sphere charts -/

public noncomputable section
open Function Filter Set IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open RiemannSphere TauCeti.RiemannSurface
open scoped RiemannSphere

/-- A finite point with finite image uses affine coordinates on both spheres. -/
theorem localMultiplicity_sphere_finite_finite (q : RiemannSphere → RiemannSphere)
    (z v : ℂ) (hv : q ↑z = ↑v) :
    localMultiplicity q ↑z = analyticOrderNatAt (fun w : ℂ ↦ affine (q ↑w) - v) z := by
  rw [localMultiplicity_def, hv, chartAt_coe, chartAt_coe]
  simp only [affine_coe, affine_symm]

/-- At a finite point mapping to infinity, use the reciprocal target coordinate. -/
theorem localMultiplicity_sphere_finite_infinity (q : RiemannSphere → RiemannSphere)
    (z : ℂ) (hv : q ↑z = infinity) :
    localMultiplicity q ↑z = analyticOrderNatAt (fun w : ℂ ↦ atInfinity (q ↑w)) z := by
  rw [localMultiplicity_def, hv, chartAt_infinity, chartAt_coe]
  simp only [atInfinity_infinity, affine_coe, affine_symm, sub_zero]

/-- At infinity with finite image, use the reciprocal source coordinate. -/
theorem localMultiplicity_sphere_infinity_finite (q : RiemannSphere → RiemannSphere)
    (v : ℂ) (hv : q infinity = ↑v) :
    localMultiplicity q infinity = analyticOrderNatAt (fun w : ℂ ↦ affine (q (reciprocal ↑w)) - v) 0 := by
  rw [localMultiplicity_def, hv, chartAt_coe, chartAt_infinity]
  simp only [affine_coe, atInfinity_infinity, atInfinity_symm]

/-- At infinity mapping to infinity, use reciprocal coordinates on both spheres. -/
theorem localMultiplicity_sphere_infinity_infinity (q : RiemannSphere → RiemannSphere)
    (hv : q infinity = infinity) :
    localMultiplicity q infinity = analyticOrderNatAt (fun w : ℂ ↦ atInfinity (q (reciprocal ↑w))) 0 := by
  rw [localMultiplicity_def, hv, chartAt_infinity]
  simp only [atInfinity_infinity, atInfinity_symm, sub_zero]
/-- A nonvanishing analytic factor does not change the order of a local power. -/
theorem analyticOrderNatAt_of_local_factor (f u : ℂ → ℂ) (z : ℂ) (n : ℕ)
    (hu : AnalyticAt ℂ u z) (hu0 : u z ≠ 0)
    (h : ∀ᶠ w in 𝓝 z, f w = (w-z)^n * u w) :
    analyticOrderNatAt f z = n := by
  have hg : AnalyticAt ℂ (fun w : ℂ ↦ (w-z)^n * u w) z :=
    ((analyticAt_id.sub analyticAt_const).pow n).mul hu
  have hh : f =ᶠ[𝓝 z] (fun w : ℂ ↦ (w-z)^n * u w) := h
  have hf : AnalyticAt ℂ f z := hg.congr hh.symm
  have he : analyticOrderAt f z = n := hf.analyticOrderAt_eq_natCast.mpr
    ⟨u, hu, hu0, by simpa only [smul_eq_mul] using h⟩
  simp [analyticOrderNatAt, he]
end ComplexGeometry
