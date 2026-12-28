module

public import ComplexGeometry.Fibration.Residue.PrincipalParts.Germ
public import ComplexGeometry.Fibration.Residue.Pairing.FirstImageResidue

/-!
# Residue germs depend only on the represented class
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

variable [T2Space M] (b : B)

/-- Equality of represented classes suffices for equality of the
residue germs even before proving that all classes are represented. -/
theorem principalPartsTrace_congr {u v : moduleStalk ((holomorphicPushforward hp).obj
    ((holomorphicPushforward hj).obj (L.pullback hj).moduleSheaf)) b}
    (h : moduleStalkMap b (principalPartsBoundary hj hs e he hd hp) u =
      moduleStalkMap b (principalPartsBoundary hj hs e he hd hp) v) :
    moduleStalkMap b (principalPartsTrace hj hs e he hd hp hpr hf η) u =
      moduleStalkMap b (principalPartsTrace hj hs e he hd hp hpr hf η) v := by
  rw [← sub_eq_zero, ← map_sub,
    exact_stalk_principalPartsBoundary hj hs e he hd hp b (u - v)] at h
  obtain ⟨w,hw⟩ := h
  rw [← sub_eq_zero, ← map_sub, ← hw]
  exact moduleStalkMap_zero _ _ (pullbackUnit_comp_principalPartsTrace hj hs e he hd hp hpr hf η) w

theorem firstImageResidue_germ (hgen : Epi (principalPartsBoundary hj hs e he hd hp))
    {U : Opens B} (hb : b ∈ U)
    (v : (L.pullback hj).sectionsOn (fibreTube (hp.comp hj).continuous U)) :
    moduleStalkMap b (firstImageResidue hj hs e he hd hp hpr hf η hgen)
      (moduleStalkMap b (principalPartsBoundary hj hs e he hd hp) (moduleGerm _ hb v)) =
    moduleGerm (canonicalLine ℂ B).moduleSheaf hb
      ((principalPartsTrace hj hs e he hd hp hpr hf η).val.app (op U) v) := by
  erw [← moduleStalkMap_comp, principalPartsBoundary_comp_firstImageResidue,
    moduleStalkMap_germ]

end IsDefiningSection

end LineCocycle

end ComplexGeometry
