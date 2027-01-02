module

import ComplexGeometry.Surface.Fibration.DirectImage.HigherSurfaceImage
import ComplexGeometry.Sheaf.DirectImage.Curve.CurveImageEuler
import ComplexGeometry.Sheaf.DirectImage.Curve.CurveUnitImage
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The holomorphic Euler characteristic of a surface over a curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [PreconnectedSpace X] (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))
  (d : Module.finrank ℂ E = 2)

open LineCocycle
variable [CompactSpace B]
include hp hpr hc d

theorem subsingleton_holomorphicCohomology_of_surface_to_curve (q : ℕ) (hq : 3 ≤ q) :
    Subsingleton (holomorphicCohomology E X q) :=
  (isCoherent_structureSheaf E X).subsingleton_above_two_of_curve hp hpr
    (isZero_holomorphicHigherDirectImage hp hpr hc d) q hq

theorem LineCocycle.subsingleton_pullback_cohomology_surface {ι : Type*} (L : LineCocycle ℂ B ι)
    (q : ℕ) (hq : 3 ≤ q) :
    Subsingleton ((L.pullback hp).cohomology q) :=
  (L.pullback hp).isCoherent.subsingleton_above_two_of_curve hp hpr
    (L.isZero_higherDirectImage_pullback_surface hp hpr hc d) q hq

/-- Leray for the full holomorphic Euler characteristic of a surface
fibered over a compact curve. No assumption on the regular genus. -/
theorem structureEulerChar_of_surface_to_curve [Nontrivial B] :
    structureEulerChar E X =
      structureEulerChar ℂ B - moduleEulerChar (holomorphicFirstDirectImage hp) := by
  have hs : Surjective p := fun b ↦ (hc b).nonempty
  obtain ⟨e⟩ := nonempty_curveDirectImageIso hp hpr hs (fun b _ ↦ (hc b).isPreconnected)
  exact (moduleEulerChar_eq_of_iso (trivialModuleIso E X)).trans <|
    ((isCoherent_structureSheaf E X).moduleEulerChar_of_curve hp hpr
      (isZero_holomorphicHigherDirectImage hp hpr hc d)).trans <|
    congrArg (· - _) (moduleEulerChar_eq_of_iso ((trivialModuleIso ℂ B) ≪≫ e)).symm

end ComplexGeometry
