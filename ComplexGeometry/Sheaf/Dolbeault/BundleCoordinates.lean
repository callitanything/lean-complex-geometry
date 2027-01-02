module

public import ComplexGeometry.Sheaf.Dolbeault.BundleComparison
public import ComplexGeometry.Sheaf.Dolbeault.BundleZeroCoordinates
import ComplexGeometry.Sheaf.Comparison.ANNS.Form.BundleFunction

/-!
# Coordinate comparisons for bundle-valued Dolbeault cohomology

On a compact Hausdorff complex manifold, the fixed display and any chosen
coordinates and local frames represent the same sheaf cohomology classes.
The equivalences compare classes, not individual forms. The model and manifold
lie in `Type` for the general-degree sheaf comparison.
-/

public noncomputable section
open ComplexGeometry ComplexGeometry.ANNSComparison TopologicalSpace HolomorphicModule
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open scoped Manifold ContDiff

namespace ComplexGeometry

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
variable {r s n : ℕ} (hf : HasLocalFrames N r) (hf' : HasLocalFrames N s)
  (e : E ≃L[ℂ] (Fin n → ℂ)) [T2Space M] [CompactSpace M]

/-- Compare fixed-model classes with classes in the given coordinates and frames. -/
@[expose] def bundleDolbeaultCoordinatesEquiv (p q : ℕ) :
    bundleDolbeaultCohomology E M N hf p q ≃ₗ[ℂ]
      presentationDolbeaultCohomology (framedBundle E M e N hf').data p q :=
  (bundleDolbeaultSheafEquiv E M N hf p q).trans
    (bundleDolbeaultEquiv E M e p N hf' q).symm

/-- The coordinate comparison preserves the class in sheaf cohomology. -/
theorem bundleDolbeaultCoordinatesEquiv_apply (p q : ℕ)
    (v : bundleDolbeaultCohomology E M N hf p q) :
    bundleDolbeaultEquiv E M e p N hf' q (bundleDolbeaultCoordinatesEquiv E M N hf hf' e p q v) =
      bundleDolbeaultSheafEquiv E M N hf p q v := by
  exact (bundleDolbeaultEquiv E M e p N hf' q).apply_symm_apply _

/-- The class-preserving coordinate comparison is unique. -/
theorem bundleDolbeaultCoordinatesEquiv_unique (p q : ℕ)
    (f : bundleDolbeaultCohomology E M N hf p q →ₗ[ℂ]
      presentationDolbeaultCohomology (framedBundle E M e N hf').data p q)
    (h : ∀ v, bundleDolbeaultEquiv E M e p N hf' q (f v) =
      bundleDolbeaultSheafEquiv E M N hf p q v) :
    f = (bundleDolbeaultCoordinatesEquiv E M N hf hf' e p q).toLinearMap := by
  apply LinearMap.ext
  intro v
  apply (bundleDolbeaultEquiv E M e p N hf' q).injective
  exact (h v).trans (bundleDolbeaultCoordinatesEquiv_apply E M N hf hf' e p q v).symm

/-- The degree-zero comparison agrees with the general-degree comparison. -/
theorem bundleDolbeaultCoordinatesEquiv_zero (q : ℕ) :
    bundleDolbeaultCoordinatesEquiv E M N hf hf' e 0 q =
      bundleDolbeaultZeroCoordinatesEquiv E M N hf hf' e q := by
  ext v
  apply (dolbeaultEquiv E M e N hf' q).injective
  rw [← bundleDolbeaultEquiv_zero E M e N hf' q]
  rw [bundleDolbeaultCoordinatesEquiv_apply, bundleDolbeaultSheafEquiv_zero,
    bundleDolbeaultZeroCoordinatesEquiv_apply]

end ComplexGeometry
