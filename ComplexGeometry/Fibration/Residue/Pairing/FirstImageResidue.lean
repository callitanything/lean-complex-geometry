module

public import ComplexGeometry.Fibration.Residue.PrincipalParts.Image
public import ComplexGeometry.Fibration.Residue.PrincipalParts.Trace
public import ComplexGeometry.Algebra.Homological.Boundary.BoundaryDescent

/-!
# The induced residue map on the first higher direct image
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

namespace LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {L : LineCocycle E M ι} {s : L.sections}
  {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] [T2Space D]
  {j : D → M} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hs : IsDefiningSection s (range j))
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (he : Topology.IsClosedEmbedding j)
  (hd : ∀ y, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (hf : ∀ b, ((p ∘ j) ⁻¹' {b}).Finite)
  (η : (canonicalLine E M).sections)

namespace IsDefiningSection

attribute [local instance] preservesFiniteLimits_holomorphicPushforward

variable [T2Space M] (hgen : Epi (principalPartsBoundary hj hs e he hd hp))

/-- Descent under the precise generation condition on the boundary. -/
def firstImageResidue :
    holomorphicFirstDirectImage hp ⟶ (canonicalLine ℂ B).moduleSheaf := by
  let h := hs.shortExact_principalPartsSequence hj e he hd
  letI : Epi (rightDerivedBoundary h (holomorphicPushforward hp)) := hgen
  exact rightDerivedBoundaryDesc h (holomorphicPushforward hp)
    (principalPartsTrace hj hs e he hd hp hpr hf η)
    (pullbackUnit_comp_principalPartsTrace hj hs e he hd hp hpr hf η)

theorem principalPartsBoundary_comp_firstImageResidue :
    principalPartsBoundary hj hs e he hd hp ≫ firstImageResidue hj hs e he hd hp hpr hf η hgen =
      principalPartsTrace hj hs e he hd hp hpr hf η := by
  let h := hs.shortExact_principalPartsSequence hj e he hd
  let : Epi (rightDerivedBoundary h (holomorphicPushforward hp)) := hgen
  exact rightDerivedBoundary_desc h (holomorphicPushforward hp)
    (principalPartsTrace hj hs e he hd hp hpr hf η)
    (pullbackUnit_comp_principalPartsTrace hj hs e he hd hp hpr hf η)

theorem principalPartsImage_comp_firstImageResidue :
    principalPartsImage hj hs e he hd hp ≫ firstImageResidue hj hs e he hd hp hpr hf η hgen =
      quotientTrace hj hs e he hd hp hpr hf η := by
  rw [← cancel_epi (cokernel.π ((holomorphicPushforward hp).map (L.pullbackUnit hj))),
    ← Category.assoc, principalPartsImage_π, quotientTrace_π,
    principalPartsBoundary_comp_firstImageResidue]

theorem firstImageResidue_unique (f : holomorphicFirstDirectImage hp ⟶
    (canonicalLine ℂ B).moduleSheaf)
    (h : principalPartsBoundary hj hs e he hd hp ≫ f = principalPartsTrace hj hs e he hd hp hpr hf η) :
    f = firstImageResidue hj hs e he hd hp hpr hf η hgen := by
  rw [← cancel_epi (principalPartsBoundary hj hs e he hd hp), h,
    principalPartsBoundary_comp_firstImageResidue]

theorem firstImageResidue_eq_zero_iff :
    firstImageResidue hj hs e he hd hp hpr hf η hgen = 0 ↔
      principalPartsTrace hj hs e he hd hp hpr hf η = 0 := by
  rw [← cancel_epi (principalPartsBoundary hj hs e he hd hp),
    principalPartsBoundary_comp_firstImageResidue, comp_zero]

end IsDefiningSection

end LineCocycle

end ComplexGeometry
