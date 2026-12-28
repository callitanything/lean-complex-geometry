module

public import ComplexGeometry.Divisor.Hypersurface.Sequence
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Sheaf.Coherent.FiniteCohomology

/-!
# Cohomology of a smooth divisor in the ambient manifold and on the divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

namespace LineCocycle

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M}

variable {κ : Type*} (K : LineCocycle E M κ) (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  {ι : Type*} {L : LineCocycle E M ι} {s : L.sections}

namespace IsDefiningSection

variable (hs : IsDefiningSection s (range i))

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ B]

variable (e : E ≃ₗ[ℂ] F × ℂ) (he : Topology.IsClosedEmbedding i)
  (hd : ∀ b, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i b))

variable [T2Space B]

/-- The cohomology of the quotient on the ambient space is that of the line
on the closed submanifold in every degree. -/
def divisorCohomologyEquiv (q : ℕ) :
    moduleCohomology (divisorModule s K) q ≃ₗ[ℂ] (K.pullback hi).cohomology q :=
  (moduleCohomologyEquiv q (hs.divisorModuleIso K hi e he hd)).trans
    (finiteDirectImageEquiv hi he.isClosedMap
      (fun y ↦ (finite_singleton y).preimage he.injective.injOn) (K.pullback hi).moduleSheaf q).symm

include hs hi e he hd

theorem moduleEulerChar_divisorModule_eq :
    moduleEulerChar (divisorModule s K) = (K.pullback hi).holomorphicEulerChar := by
  rw [holomorphicEulerChar_def, moduleEulerChar]
  congr 1
  funext q
  rw [(hs.divisorCohomologyEquiv K hi e he hd q).finrank_eq]

theorem arithmeticGenus_eq_one_sub :
    arithmeticGenus s = 1 - structureEulerChar F B := by
  rw [arithmeticGenus,divisorStructureModule,hs.moduleEulerChar_divisorModule_eq _ hi e he hd,
    structureEulerChar]
  exact congrArg (1 - ·) (holomorphicEulerChar_eq_of_picardClass rfl)

end IsDefiningSection

end LineCocycle

end ComplexGeometry
