module

public import ComplexGeometry.LineBundle.Cohomology.FinitePullbackCohomology
public import ComplexGeometry.Divisor.Hypersurface.Cohomology

/-!
# The cohomology map of the divisor projection is ordinary restriction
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

theorem divisorCohomologyEquiv_projection (q : ℕ) (x : K.cohomology q) :
    hs.divisorCohomologyEquiv K hi e he hd q (moduleCohomologyMap q (divisorProjection s K) x) =
      K.finiteCohomologyPullback hi he.isClosedMap
        (fun y ↦ (finite_singleton y).preimage he.injective.injOn) q x := by
  apply (finiteDirectImageEquiv hi he.isClosedMap
    (fun y ↦ (finite_singleton y).preimage he.injective.injOn)
      (K.pullback hi).moduleSheaf q).injective
  rw [K.finiteDirectImageEquiv_pullback,divisorCohomologyEquiv,LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  change moduleCohomologyMap q (hs.divisorModuleIso K hi e he hd).hom
    (moduleCohomologyMap q (divisorProjection s K) x) = _
  rw [← moduleCohomologyMap_comp,hs.divisorProjection_comp_divisorModuleIso_hom]

theorem divisorCohomologyEquiv_projection_zero (x : K.cohomology 0) :
    (K.pullback hi).cohomologyZero
      (hs.divisorCohomologyEquiv K hi e he hd 0 (moduleCohomologyMap 0 (divisorProjection s K) x)) =
    K.pullbackSections hi (K.cohomologyZero x) := by
  rw [hs.divisorCohomologyEquiv_projection,K.finiteCohomologyPullback_zero]

end IsDefiningSection

end LineCocycle

end ComplexGeometry
