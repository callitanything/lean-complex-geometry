module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Dolbeault
public import ANNS.ChapterIII.DolbeaultHarmonicIso

/-!
# Harmonic representatives of module cohomology classes
-/

@[expose] public noncomputable section

open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory
open HolBundle.Presentation

namespace ComplexGeometry.ANNSComparison

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
variable {r : ℕ} (hf : HolomorphicModule.HasLocalFrames N r)
variable (g : Fundamental.Metric (pure E M e))
variable (h : (framedBundle E M e N hf).data.Metric)

/-- The harmonic representative determines a module cohomology class. -/
def harmonicEquiv (q : ℕ) :
    Hodge.harmonic g h 0 q ≃ₗ[ℂ] moduleCohomology N q :=
  (Hodge.harmonicIso g h 0 q).trans (dolbeaultEquiv E M e N hf q)

/-- The map sends a harmonic form to its Dolbeault class before comparison. -/
theorem harmonicEquiv_apply (q : ℕ) (v : Hodge.harmonic g h 0 q) :
    harmonicEquiv E M e N hf g h q v =
      dolbeaultEquiv E M e N hf q (Hodge.harmonicToClass g h 0 q v) := rfl

/-- Every class has a unique harmonic representative for the chosen metrics. -/
theorem existsUnique_harmonic (q : ℕ) (u : moduleCohomology N q) :
    ∃! v, harmonicEquiv E M e N hf g h q v = u :=
  ⟨(harmonicEquiv E M e N hf g h q).symm u,
    (harmonicEquiv E M e N hf g h q).apply_symm_apply u,
    fun _ hv ↦ (harmonicEquiv E M e N hf g h q).injective
      (hv.trans ((harmonicEquiv E M e N hf g h q).apply_symm_apply u).symm)⟩

end ComplexGeometry.ANNSComparison
