module

import ComplexGeometry.Curve.Map.FiniteCurveComponents
import ComplexGeometry.Fibration.Sphere.Rank.HigherVanishing
import ComplexGeometry.Sheaf.Coherent.Grauert
import ComplexGeometry.Sheaf.Coherent.FiniteCohomology
public import ComplexGeometry.Sheaf.Cohomology.Euler.ModuleEulerChar
import ComplexGeometry.Curve.Sphere.Basic

/-!
# Vanishing in degrees at least two on every compact complex curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped RiemannSphere

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [CompactSpace B] [T2Space B]

open CategoryTheory

variable {A : SheafOfModules.{0} (holomorphicStructureSheaf ℂ B)}

/-- Apply finite direct image and Grauert's theorem to a finite map
to the sphere. The curve need not be connected. -/
theorem IsCoherent.subsingleton_cohomology_curve (hA : IsCoherent A) (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (moduleCohomology A q) := by
  obtain ⟨f,hf,hd⟩ := exists_finite_sphere_map B
  have hp := hf.continuous.isProperMap
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hq
  have := RiemannSphere.subsingleton_moduleCohomology_add_two (hA.directImage hf hp) n
  exact (finiteDirectImageEquiv hf hp.isClosedMap hd A (n+2)).injective.subsingleton

theorem IsCoherent.moduleEulerChar_eq_index01_curve (hA : IsCoherent A) :
    moduleEulerChar A = moduleIndex01 A :=
  moduleEulerChar_eq_index01 hA.subsingleton_cohomology_curve

end ComplexGeometry
