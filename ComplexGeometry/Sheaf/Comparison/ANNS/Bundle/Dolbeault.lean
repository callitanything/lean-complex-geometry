module

import ComplexGeometry.Manifold.Hermitian.ModelCoordinates

public import ComplexGeometry.Sheaf.Dolbeault.Presentation
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Presentation
public import ComplexGeometry.Sheaf.Duality.Groups.Basic
import ComplexGeometry.Sheaf.Duality.Groups.Excess
public import ANNS.ChapterIII.SerreSheafCoefficients

/-!
# Dolbeault cohomology of a locally framed module
-/

public noncomputable section

open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory
open ANNS.ChapterII

namespace ComplexGeometry.ANNSComparison

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
variable {r : ℕ} (hf : HolomorphicModule.HasLocalFrames N r)

/-- Compare Dolbeault classes of the recovered bundle with module cohomology. -/
@[expose] def dolbeaultEquiv (q : ℕ) :
    presentationDolbeaultCohomology (framedBundle E M e N hf).data 0 q ≃ₗ[ℂ] moduleCohomology N q :=
  (Serre.ordinary (pure E M e) (framedBundleIso E M e N hf) q).trans
    (SerreDuality.groupComparison E M e N q)

include hf in
set_option backward.isDefEq.respectTransparency false in
/-- Cohomology of a locally framed module on a compact Hausdorff manifold is
finite-dimensional. The model may lie in any universe. The manifold lies in
`Type` for module cohomology. -/
theorem finiteDimensional_cohomology (q : ℕ) : FiniteDimensional ℂ (moduleCohomology N q) := by
  let c := modelCoordinates E
  have := (Serre.finite_pair (pure E M c) (framedBundleIso E M c N hf) q 0).1
  exact Module.Finite.equiv (SerreDuality.groupComparison E M c N q)

include hf in
/-- Cohomology of a locally framed module on a compact Hausdorff manifold
vanishes above the complex dimension. The model may lie in any universe. The
manifold lies in `Type` for module cohomology. -/
theorem subsingleton_cohomology {q : ℕ} (hq : Module.finrank ℂ E < q) :
    Subsingleton (moduleCohomology N q) := by
  let c := modelCoordinates E
  have := SerreDuality.exceeds_abstract (pure E M c) (framedBundleIso E M c N hf) hq
  exact (SerreDuality.groupComparison E M c N q).symm.injective.subsingleton

end ComplexGeometry.ANNSComparison
