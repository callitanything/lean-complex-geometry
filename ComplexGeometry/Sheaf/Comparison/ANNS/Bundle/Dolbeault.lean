module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Presentation
public import ComplexGeometry.Sheaf.Duality.Groups.Basic
public import ComplexGeometry.Sheaf.Duality.Groups.Excess

/-!
# Dolbeault cohomology of a locally framed module
-/

@[expose] public noncomputable section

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
def dolbeaultEquiv (q : ℕ) :
    HolBundle.Presentation.Dolbeault.Dol (framedBundle E M e N hf).data 0 q ≃ₗ[ℂ] moduleCohomology N q :=
  (Serre.ordinary (pure E M e) (framedBundleIso E M e N hf) q).trans
    (SerreDuality.groupComparison E M e N q)

include e hf in
set_option backward.isDefEq.respectTransparency false in
/-- Every cohomology group of a locally framed module is finite-dimensional. -/
theorem finiteDimensional_cohomology (q : ℕ) : FiniteDimensional ℂ (moduleCohomology N q) := by
  have := (Serre.finite_pair (pure E M e) (framedBundleIso E M e N hf) q 0).1
  exact Module.Finite.equiv (SerreDuality.groupComparison E M e N q)

include e hf in
/-- Cohomology vanishes above the complex dimension. -/
theorem subsingleton_cohomology {q : ℕ} (hq : n < q) :
    Subsingleton (moduleCohomology N q) := by
  have := SerreDuality.exceeds_abstract (pure E M e) (framedBundleIso E M e N hf) hq
  exact (SerreDuality.groupComparison E M e N q).symm.injective.subsingleton

end ComplexGeometry.ANNSComparison
