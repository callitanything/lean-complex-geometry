module

import ComplexGeometry.Surface.Fibration.DirectImage.SurfaceImageEuler
import ComplexGeometry.Curve.Degree.CurveEulerChar
import ComplexGeometry.Fibration.DirectImage.CurvePullbackUnit
import ComplexGeometry.LineBundle.Projection.PullbackProjection
import ComplexGeometry.Curve.Canonical.CurveCanonicalDegree
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
import ComplexGeometry.Sheaf.DirectImage.Curve.CurveImageEuler
import ComplexGeometry.Surface.Fibration.DirectImage.HigherSurfaceImage

/-!
# Degree of the first image line and the holomorphic Euler characteristic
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
variable [CompactSpace B] [Nontrivial B] {ι κ : Type*} (L : LineCocycle ℂ B ι)
  {R : LineCocycle ℂ B κ} (φ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)

include hpr hc d φ

theorem structureEulerChar_eq_sub_firstImage :
    structureEulerChar E X = structureEulerChar ℂ B - R.holomorphicEulerChar :=
  (structureEulerChar_of_surface_to_curve hp hpr hc d).trans
    (congrArg (_ - ·) (moduleEulerChar_eq_of_iso φ).symm)

theorem LineCocycle.holomorphicEulerChar_pullback_surface :
    (L.pullback hp).holomorphicEulerChar =
      L.holomorphicEulerChar - (R.tensor L).holomorphicEulerChar := by
  have hs : Surjective p := fun b ↦ (hc b).nonempty
  let := L.isIso_pullbackUnit_of_curve hp hpr hs (fun b _ ↦ (hc b).isPreconnected)
  exact ((L.pullback hp).isCoherent.moduleEulerChar_of_curve hp hpr
    (L.isZero_higherDirectImage_pullback_surface hp hpr hc d)).trans
      (congrArg₂ (· - ·) (moduleEulerChar_eq_of_iso (asIso (L.pullbackUnit hp))).symm
        (moduleEulerChar_eq_of_iso (L.pullbackProjectionIso hp 1 φ)).symm)

variable [ConnectedSpace B]

theorem structureEulerChar_eq_neg_degree_firstImage :
    structureEulerChar E X = -R.degree := by
  rw [structureEulerChar_eq_sub_firstImage hp hpr hc d φ, structureEulerChar_curve,
    R.holomorphicEulerChar_curve]
  ring

theorem LineCocycle.holomorphicEulerChar_pullback_eq_structure :
    (L.pullback hp).holomorphicEulerChar = structureEulerChar E X := by
  rw [L.holomorphicEulerChar_pullback_surface hp hpr hc d φ,
    L.holomorphicEulerChar_curve, (R.tensor L).holomorphicEulerChar_curve,
    degree_tensor, structureEulerChar_eq_neg_degree_firstImage hp hpr hc d φ]
  ring

/-- Degree of the predicted base line, prior to identifying its class
with the class of the canonical image. -/
theorem degree_firstImage_hom_canonicalLine :
    (R.homLine (canonicalLine ℂ B)).degree =
      2 * (curveGenus B : ℤ) - 2 + structureEulerChar E X := by
  rw [degree_homLine,degree_canonicalLine,
    structureEulerChar_eq_neg_degree_firstImage hp hpr hc d φ,sub_eq_add_neg _ R.degree]

end ComplexGeometry
