module

public import ComplexGeometry.Sheaf.Duality.BundleEvaluation
public import ComplexGeometry.Sheaf.Duality.PairingCoordinates
import ComplexGeometry.Sheaf.Duality.IntegralDegree
public import ComplexGeometry.Manifold.Hermitian.Decomposition

/-!
# Coordinate formulas for bundle-valued evaluation

For fixed canonical-line coefficients, changing coordinates multiplies the
integral by the determinant. The manifold is compact and Hausdorff and the
module has local frames of fixed finite rank. The model may lie in any
universe. The manifold lies in `Type` for module cohomology.
-/

public noncomputable section
open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.FormComparison
open TopologicalSpace HolomorphicModule
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open scoped Manifold ContDiff

namespace ComplexGeometry.SerreDuality

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable [T2Space M] [CompactSpace M]
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
variable {r s : ℕ} (hf : HasLocalFrames N r) (hf' : HasLocalFrames N s)
variable (e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ))
variable (G : Fundamental.Metric (pure E M e))

/-- On a compact Hausdorff complex manifold of dimension `n`, compare dual-bundle Dolbeault classes
of type `(n, l)` in the fixed display with those in the chosen coordinates and local frames.
Corresponding classes have the same image in cohomology with canonical-line coefficients, by
`dualBundleDolbeaultCoordinatesEquiv_apply`. When the bundle-valued classes also correspond, the
integral of the pairing changes by the determinant in `bundleSerreIntegral_change_coordinates`. -/
@[expose] def dualBundleDolbeaultCoordinatesEquiv (l : ℕ) :
    dualBundleDolbeaultCohomology E M N hf (Module.finrank ℂ E) l ≃ₗ[ℂ]
      presentationDolbeaultCohomology (Dual.bundle (framedBundle E M e N hf').data).data
        (Module.finrank ℂ E) l :=
  (dualDolbeaultEquiv E M (modelCoordinates E) N hf l).trans
    (dualDolbeaultEquiv E M e N hf' l).symm

/-- The dual-bundle coordinate comparison preserves the canonical-line class. -/
theorem dualBundleDolbeaultCoordinatesEquiv_apply (l : ℕ)
    (w : dualBundleDolbeaultCohomology E M N hf (Module.finrank ℂ E) l) :
    dualDolbeaultEquiv E M e N hf' l (dualBundleDolbeaultCoordinatesEquiv E M N hf hf' e l w) =
      dualDolbeaultEquiv E M (modelCoordinates E) N hf l w :=
  (dualDolbeaultEquiv E M e N hf' l).apply_symm_apply _

/-- The class-preserving coordinate comparison for the dual bundle is unique. -/
theorem dualBundleDolbeaultCoordinatesEquiv_unique (l : ℕ)
    (f : dualBundleDolbeaultCohomology E M N hf (Module.finrank ℂ E) l →ₗ[ℂ]
      presentationDolbeaultCohomology (Dual.bundle (framedBundle E M e N hf').data).data
        (Module.finrank ℂ E) l)
    (H : ∀ w, dualDolbeaultEquiv E M e N hf' l (f w) =
      dualDolbeaultEquiv E M (modelCoordinates E) N hf l w) :
    f = (dualBundleDolbeaultCoordinatesEquiv E M N hf hf' e l).toLinearMap := by
  apply LinearMap.ext
  intro w
  apply (dualDolbeaultEquiv E M e N hf' l).injective
  exact (H w).trans (dualBundleDolbeaultCoordinatesEquiv_apply E M N hf hf' e l w).symm

/-- For fixed classes with canonical-line coefficients, the determinant accounts
for the change from arbitrary coordinates to the fixed model coordinates. -/
theorem bundleSerreIntegral_change_coordinates {q l : ℕ}
    (v : bundleDolbeaultCycles E M N hf 0 q)
    (w : dualBundleDolbeaultCycles E M N hf (Module.finrank ℂ E) l)
    (v' : closedDolbeaultForms (framedBundle E M e N hf').data 0 q)
    (w' : closedDolbeaultForms (Dual.bundle (framedBundle E M e N hf').data).data
      (Module.finrank ℂ E) l)
    (hv : dolbeaultEquiv E M (modelCoordinates E) N hf q (dolbeaultClass v) =
      dolbeaultEquiv E M e N hf' q (dolbeaultClass v'))
    (hw : dualDolbeaultEquiv E M (modelCoordinates E) N hf l (dolbeaultClass w) =
      dualDolbeaultEquiv E M e N hf' l (dolbeaultClass w')) :
    LinearMap.det ((modelCoordinates E).toContinuousLinearMap ∘L e.symm.toContinuousLinearMap).toLinearMap *
      serreFormIntegral G v' w' = bundleSerreIntegral E M N hf v w := by
  by_cases h : q + l = Module.finrank ℂ E
  ·
    let x := dolbeaultEquiv E M (modelCoordinates E) N hf q (dolbeaultClass v)
    let y := dualDolbeaultEquiv E M (modelCoordinates E) N hf l (dolbeaultClass w)
    calc
      _ = LinearMap.det ((modelCoordinates E).toContinuousLinearMap ∘L e.symm.toContinuousLinearMap).toLinearMap *
          serrePairing E M e N hf' h x y := by
        dsimp only [x, y]
        rw [hv, hw, serrePairing_integral E M e N hf' G h v' w']
      _ = serrePairing E M (modelCoordinates E) N hf' h x y :=
        serrePairing_change E M (modelCoordinates E) e N hf' h x y
      _ = serrePairing E M (modelCoordinates E) N hf h x y :=
        (serrePairing_eq_of_frames E M (modelCoordinates E) N hf hf' h x y).symm
      _ = bundleSerreIntegral E M N hf v w := by
        dsimp only [x, y]
        exact (serrePairing_integral E M (modelCoordinates E) N hf
          (Tangent.Hermitian.choose (pure E M (modelCoordinates E))) h v w).trans
            (bundleSerreIntegral_eq E M N hf _ v w).symm
  · rw [serreFormIntegral_eq_zero E M N hf' e G h v' w',
      bundleSerreIntegral_eq_zero E M N hf h v w, mul_zero]

end ComplexGeometry.SerreDuality

namespace ComplexGeometry.SerreDuality

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  (N : SheafOfModules.{0} (holomorphicStructureSheaf E M)) {r : ℕ} (hf : HasLocalFrames N r)

/-- The evaluation top form is the fixed-coordinate wedge product, sent to
typed forms. The bundle-valued form is the first factor. -/
theorem bundleEvaluationTopForm_eq_coordinates {q l : ℕ} (h : q + l = Module.finrank ℂ E)
    (v : bundleDolbeaultCycles E M N hf 0 q)
    (w : dualBundleDolbeaultCycles E M N hf (Module.finrank ℂ E) l) :
    bundleEvaluationTopForm E M N hf h v w = formEquiv (modelCoordinates E) _ _
      (FormSheaf.wedgeCycle (Partners.evaluation (framedBundle E M (modelCoordinates E) N hf).data)
        v w h).val := rfl

end ComplexGeometry.SerreDuality
