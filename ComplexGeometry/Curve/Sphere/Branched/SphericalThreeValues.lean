module
import ComplexGeometry.Curve.Sphere.Branched.ThreeValueTransport
import ComplexGeometry.Curve.Sphere.Branched.DihedralRamification
import ComplexGeometry.Curve.Sphere.Branched.Spherical233
import ComplexGeometry.Curve.Sphere.Branched.Spherical234
import ComplexGeometry.Curve.Sphere.Branched.Spherical235
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Curve.Sphere.Charts
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
import ComplexGeometry.Curve.Sphere.Branched.DihedralFinite
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # Three-value maps for spherical multiplicities -/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open RiemannSphere TauCeti.RiemannSurface
open scoped RiemannSphere

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]

open scoped Classical in
/-- A spherical multiplicity triple is realized above any three distinct points of a genus-zero curve. -/
theorem exists_threeValueMap_of_spherical_orders (hg : curveGenus B = 0)
    (a b c : B) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (k j : ℕ)
    (hkj : (k = 2 ∧ 2 ≤ j) ∨ (k = 3 ∧ (j = 3 ∨ j = 4 ∨ j = 5))) :
    ∃ q : RiemannSphere → B, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q ∧ IsClosedMap q ∧
      Surjective q ∧ (∀ y, (q ⁻¹' {y}).Finite) ∧
      ∀ x, localMultiplicity q x =
        if q x = a then 2 else if q x = b then k else if q x = c then j else 1 := by
  rcases hkj with ⟨rfl,hj⟩ | ⟨rfl,hj⟩
  · exact exists_threeValueMap_of_sphere hg a b c hab hac hbc 2 2 j
      (dihedralSphereMap j) (contMDiff_dihedralSphereMap j (by omega))
      (dihedralSphereMap_surjective j (by omega)) (dihedralSphereMap_finite_fiber j (by omega))
      (dihedralSphereMap_localMultiplicity_all j (by omega))
  · rcases hj with rfl | rfl | rfl
    · exact exists_threeValueMap_of_sphere hg a b c hab hac hbc 2 3 3
        spherical233Map contMDiff_spherical233Map spherical233Map_surjective
        spherical233Map_finite_fiber spherical233_localMultiplicity_all
    · exact exists_threeValueMap_of_sphere hg a b c hab hac hbc 2 3 4
        spherical234Map contMDiff_spherical234Map spherical234Map_surjective
        spherical234Map_finite_fiber spherical234_localMultiplicity_all
    · exact exists_threeValueMap_of_sphere hg a b c hab hac hbc 2 3 5
        spherical235Map contMDiff_spherical235Map spherical235Map_surjective
        spherical235Map_finite_fiber spherical235_localMultiplicity_all
end ComplexGeometry
