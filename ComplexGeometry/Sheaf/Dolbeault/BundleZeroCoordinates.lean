module

public import ComplexGeometry.Sheaf.Dolbeault.Bundle

/-!
# Coordinate comparison in holomorphic degree zero

On a compact Hausdorff manifold, locally framed modules have a Dolbeault
comparison in degree zero for models in any universe. The comparison preserves
the common module cohomology class, including when the ranks of local frames
differ. The manifold lies in `Type` for module cohomology.
-/

public noncomputable section
open ComplexGeometry ComplexGeometry.ANNSComparison TopologicalSpace HolomorphicModule
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open scoped Manifold ContDiff

namespace ComplexGeometry

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
variable {r s n : ℕ} (hf : HasLocalFrames N r) (hf' : HasLocalFrames N s)
  (e : E ≃L[ℂ] (Fin n → ℂ)) [T2Space M] [CompactSpace M]

/-- Compare degree-zero Dolbeault classes through module cohomology. -/
@[expose] def bundleDolbeaultZeroCoordinatesEquiv (q : ℕ) :
    bundleDolbeaultCohomology E M N hf 0 q ≃ₗ[ℂ]
      presentationDolbeaultCohomology (framedBundle E M e N hf').data 0 q :=
  (bundleDolbeaultZeroEquiv E M N hf q).trans (dolbeaultEquiv E M e N hf' q).symm

/-- The comparison preserves the module cohomology class. -/
theorem bundleDolbeaultZeroCoordinatesEquiv_apply (q : ℕ)
    (v : bundleDolbeaultCohomology E M N hf 0 q) :
    dolbeaultEquiv E M e N hf' q (bundleDolbeaultZeroCoordinatesEquiv E M N hf hf' e q v) =
      bundleDolbeaultZeroEquiv E M N hf q v := by
  exact (dolbeaultEquiv E M e N hf' q).apply_symm_apply _

/-- The class-preserving degree-zero comparison is unique. -/
theorem bundleDolbeaultZeroCoordinatesEquiv_unique (q : ℕ)
    (f : bundleDolbeaultCohomology E M N hf 0 q →ₗ[ℂ]
      presentationDolbeaultCohomology (framedBundle E M e N hf').data 0 q)
    (h : ∀ v, dolbeaultEquiv E M e N hf' q (f v) = bundleDolbeaultZeroEquiv E M N hf q v) :
    f = (bundleDolbeaultZeroCoordinatesEquiv E M N hf hf' e q).toLinearMap := by
  apply LinearMap.ext
  intro v
  apply (dolbeaultEquiv E M e N hf' q).injective
  exact (h v).trans (bundleDolbeaultZeroCoordinatesEquiv_apply E M N hf hf' e q v).symm

end ComplexGeometry
