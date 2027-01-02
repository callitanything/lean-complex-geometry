module
public import ComplexGeometry.Curve.Sphere.Branched.DihedralMap
public import TauCeti.Analysis.Complex.RiemannSurface.Degree
public import ComplexGeometry.Curve.Sphere.Basic

/-! # Finiteness of the dihedral sphere map -/

public noncomputable section
open Function Set IsManifold
open scoped ContDiff Manifold
namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

/-- The dihedral map takes distinct values at one and infinity. -/
theorem dihedralSphereMap_nonconstant (n : ℕ) :
    ∃ x y, dihedralSphereMap n x ≠ dihedralSphereMap n y := by
  refine ⟨↑(1 : ℂ), infinity, ?_⟩
  rw [dihedralSphereMap_pole n 1 (by simp), dihedralSphereMap_infinity]
  exact OnePoint.infty_ne_coe 1

/-- Every dihedral map with positive exponent is a finite holomorphic map. -/
@[expose] def dihedralFiniteMap (n : ℕ) (hn : 0 < n) :
    TauCeti.RiemannSurface.FiniteHolomorphicMap RiemannSphere RiemannSphere := by
  exact TauCeti.RiemannSurface.FiniteHolomorphicMap.ofMDifferentiable
    ((contMDiff_dihedralSphereMap n hn).mdifferentiable (by simp))
    (dihedralSphereMap_nonconstant n)

/-- Positive-exponent dihedral maps are surjective. -/
theorem dihedralSphereMap_surjective (n : ℕ) (hn : 0 < n) :
    Surjective (dihedralSphereMap n) := by
  simpa only [dihedralFiniteMap, TauCeti.RiemannSurface.FiniteHolomorphicMap.coe_ofMDifferentiable] using
    (dihedralFiniteMap n hn).surjective

/-- Every fiber of a positive-exponent dihedral map is finite. -/
theorem dihedralSphereMap_finite_fiber (n : ℕ) (hn : 0 < n) (y : RiemannSphere) :
    (dihedralSphereMap n ⁻¹' {y}).Finite := by
  simpa only [dihedralFiniteMap, TauCeti.RiemannSurface.FiniteHolomorphicMap.coe_ofMDifferentiable] using
    (dihedralFiniteMap n hn).finite_fiber y
end ComplexGeometry
