module

public import ComplexGeometry.Manifold.Meromorphic.Field
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Algebraic dimension of a connected complex manifold
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

universe v

variable (E : Type*) (M : Type v) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]

/-- Transcendence degree of the meromorphic function field over the complex
constants. The cardinal-valued definition also applies to noncompact spaces. -/
def algebraicDimension [ConnectedSpace M] : Cardinal.{v} :=
  Algebra.trdeg ℂ (meromorphicFunctions E M)

variable [ConnectedSpace M]

theorem meromorphicFunctions.injective_constants :
    Injective (algebraMap ℂ (meromorphicFunctions E M)) :=
  (algebraMap ℂ (meromorphicFunctions E M)).injective

theorem algebraicDimension_eq_zero_iff :
    algebraicDimension E M = 0 ↔ Surjective (algebraMap ℂ (meromorphicFunctions E M)) := by
  rw [algebraicDimension, trdeg_eq_zero_iff]
  constructor
  · intro h
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral.2
  · intro h
    constructor
    intro u
    obtain ⟨c, rfl⟩ := h u
    exact isAlgebraic_algebraMap _

theorem exists_transcendental_meromorphicFunction (h : algebraicDimension E M ≠ 0) :
    ∃ f : meromorphicFunctions E M, Transcendental ℂ f := by
  by_contra hn
  apply h
  rw [algebraicDimension, trdeg_eq_zero_iff]
  exact ⟨fun f ↦ Classical.byContradiction fun hf ↦ hn ⟨f, hf⟩⟩

theorem exists_nonconstant_meromorphicFunction (h : algebraicDimension E M ≠ 0) :
    ∃ f : meromorphicFunctions E M, ∀ c : ℂ, f ≠ algebraMap ℂ (meromorphicFunctions E M) c := by
  obtain ⟨f, hf⟩ := exists_transcendental_meromorphicFunction E M h
  exact ⟨f, fun c he ↦ hf (he.symm ▸ isAlgebraic_algebraMap c)⟩

end ComplexGeometry
