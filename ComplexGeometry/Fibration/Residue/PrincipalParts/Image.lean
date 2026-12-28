module

public import ComplexGeometry.Fibration.Residue.PrincipalParts.Boundary

/-!
# The image of principal parts in the first higher direct image
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

attribute [local instance] preservesFiniteLimits_holomorphicPushforward

namespace LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable {F : Type*} {D : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace D] [ChartedSpace F D] {j : D → M} (hj : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ j)
  {s : L.sections} (hs : IsDefiningSection s (range j))
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ D]
  (e : E ≃ₗ[ℂ] F × ℂ) (he : Topology.IsClosedEmbedding j)
  (hd : ∀ y, Function.Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) j y))

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  {B : Type} [TopologicalSpace B] [ChartedSpace G B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,G) ∞ p)

namespace IsDefiningSection

/-- The quotient by locally liftable principal parts embeds into
the first higher direct image, without a generation hypothesis. -/
def principalPartsImage :
    cokernel ((holomorphicPushforward hp).map (L.pullbackUnit hj)) ⟶
      holomorphicFirstDirectImage hp :=
  cokernel.desc _ _ (pullbackUnit_comp_principalPartsBoundary hj hs e he hd hp)

theorem principalPartsImage_π :
    cokernel.π ((holomorphicPushforward hp).map (L.pullbackUnit hj)) ≫
      principalPartsImage hj hs e he hd hp = principalPartsBoundary hj hs e he hd hp :=
  cokernel.π_desc _ _ _

theorem mono_principalPartsImage : Mono (principalPartsImage hj hs e he hd hp) :=
  (exact_principalPartsBoundary hj hs e he hd hp).mono_cokernelDesc

theorem isIso_principalPartsImage_iff :
    IsIso (principalPartsImage hj hs e he hd hp) ↔ Epi (principalPartsBoundary hj hs e he hd hp) := by
  rw [← principalPartsImage_π]
  constructor
  · intro h
    infer_instance
  · intro h
    have := mono_principalPartsImage hj hs e he hd hp
    have := epi_of_epi (cokernel.π _) (principalPartsImage hj hs e he hd hp)
    exact isIso_of_mono_of_epi _

end IsDefiningSection

end LineCocycle

end ComplexGeometry
