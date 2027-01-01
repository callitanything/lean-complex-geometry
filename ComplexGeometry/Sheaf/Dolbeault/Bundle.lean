module

public import ComplexGeometry.Manifold.Hermitian.ModelCoordinates
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Dolbeault
import ANNS.ChapterIII.SmoothMetricExists

/-!
# Dolbeault cohomology with bundle coefficients

A locally framed module determines the bundle used for forms in the fixed model
coordinates. Its Dolbeault group is the quotient of closed forms by exact forms.
On a compact Hausdorff manifold the group in holomorphic degree zero computes
module cohomology. The model may lie in any universe. The manifold is in `Type` as required by
module cohomology.
-/

public noncomputable section

open ComplexGeometry ComplexGeometry.ANNSComparison TopologicalSpace
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open ANNS.NonnegativeCohomology HolomorphicModule
open scoped Manifold ContDiff

namespace ComplexGeometry

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
variable {r : ℕ} (hf : HasLocalFrames N r)

/-- A Hermitian metric on the bundle determined by the given local frames. -/
abbrev BundleMetric := (framedBundle E M (modelCoordinates E) N hf).data.Metric

/-- On a Hausdorff paracompact manifold the bundle of a locally framed module
admits a smooth Hermitian metric. -/
theorem BundleMetric.nonempty [T2Space M] [ParacompactSpace M] :
    Nonempty (BundleMetric E M N hf) :=
  (framedBundle E M (modelCoordinates E) N hf).data.metric_exists

/-- Smooth forms of type `(p,q)` with values in the bundle of `N`. -/
abbrev bundleForms (p q : ℕ) := (framedBundle E M (modelCoordinates E) N hf).data.Form ⊤ p q

/-- The Dolbeault differential on forms with values in the bundle of `N`. -/
abbrev bundleDelBar (p q : ℕ) := (framedBundle E M (modelCoordinates E) N hf).data.dbar ⊤ p q

/-- Closed forms with values in the bundle of `N`. -/
abbrev bundleDolbeaultCycles (p q : ℕ) : Submodule ℂ (bundleForms E M N hf p q) :=
  cycles (bundleDelBar E M N hf p) q

/-- Exact forms, viewed as a subspace of the closed forms. -/
abbrev bundleDolbeaultBoundaries (p q : ℕ) : Submodule ℂ (bundleDolbeaultCycles E M N hf p q) :=
  boundaries (bundleDelBar E M N hf p)
    (fun _ s ↦ (framedBundle E M (modelCoordinates E) N hf).data.dbar_square s) q

/-- The Dolbeault quotient of closed forms by exact forms. -/
abbrev bundleDolbeaultCohomology (p q : ℕ) :=
  Dolbeault.Dol (framedBundle E M (modelCoordinates E) N hf).data p q

/-- The Dolbeault class represented by a closed bundle-valued form. -/
@[expose] def bundleDolbeaultClass (p q : ℕ) : bundleDolbeaultCycles E M N hf p q →ₗ[ℂ]
    bundleDolbeaultCohomology E M N hf p q :=
  classOf (bundleDelBar E M N hf p)
    (fun _ s ↦ (framedBundle E M (modelCoordinates E) N hf).data.dbar_square s) q

/-- In antiholomorphic degree zero there are no nonzero exact forms. -/
theorem bundleDolbeaultBoundaries_zero (p : ℕ) :
    bundleDolbeaultBoundaries E M N hf p 0 = ⊥ := rfl

/-- A closed form represents zero exactly when it is exact. -/
theorem bundleDolbeaultClass_eq_zero_iff (p q : ℕ)
    (v : bundleDolbeaultCycles E M N hf p q) :
    bundleDolbeaultClass E M N hf p q v = 0 ↔
      v ∈ bundleDolbeaultBoundaries E M N hf p q := by
  change (bundleDolbeaultBoundaries E M N hf p q).mkQ v = 0 ↔ _
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]

/-- Every Dolbeault class has a closed representative. -/
theorem bundleDolbeaultClass_surjective (p q : ℕ) :
    Function.Surjective (bundleDolbeaultClass E M N hf p q) :=
  (bundleDolbeaultBoundaries E M N hf p q).mkQ_surjective

variable [T2Space M] [CompactSpace M]

/-- Degree-zero Dolbeault classes compute the cohomology of the locally framed module. -/
@[expose] def bundleDolbeaultZeroEquiv (q : ℕ) : bundleDolbeaultCohomology E M N hf 0 q ≃ₗ[ℂ]
    moduleCohomology N q := dolbeaultEquiv E M (modelCoordinates E) N hf q

end ComplexGeometry
