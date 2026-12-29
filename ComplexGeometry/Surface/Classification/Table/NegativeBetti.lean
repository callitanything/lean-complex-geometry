module

public import ComplexGeometry.Surface.Classification.Table.Negative
public import ComplexGeometry.Manifold.Modification.FiniteCentreHomology
public import ComplexGeometry.Surface.ProjectivePlane.FirstHomology

/-!
# Separating the negative rows by their first Betti numbers
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

open scoped ENat ProjectivePlane

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

omit [CompactSpace X] in
theorem IsRationalSurface.subsingleton_firstHomology (h : IsRationalSurface E X) :
    Subsingleton (FirstHomology X) := by
  obtain ⟨hX,Y,t,c,a,hT,hK,hC,⟨Z,t',c',a',ht,hk,hc,f,g,hf,hg⟩,⟨e⟩⟩ := h
  let := ProjectivePlane.subsingleton_firstHomology
  let : Subsingleton (FirstHomology Y) :=
    (FirstHomology.homeomorphEquiv e.toHomeomorph).injective.subsingleton
  let : Subsingleton (FirstHomology Z) :=
    (hg.bijective_firstHomology_map hX.dimension.ge).injective.subsingleton
  exact (hf.bijective_firstHomology_map hX.dimension.ge).surjective.subsingleton

omit [CompactSpace X] in
theorem IsRationalSurface.firstBettiNumber_eq_zero (h : IsRationalSurface E X) :
    firstBettiNumber X = 0 := by
  let := h.subsingleton_firstHomology
  exact bettiNumber_eq_zero_of_subsingleton X 1

omit [ConnectedSpace X] in
theorem IsRuledSurface.one_lt_firstBettiNumber {g : ℕ} (h : IsRuledSurface E X g)
    (hg : 0 < g) : 1 < firstBettiNumber X := by
  rw [h.firstBettiNumber_eq]
  exact_mod_cast (show 1 < 2 * g by omega)

omit [ConnectedSpace X] in
theorem IsRuledSurface.genus_unique {g g' : ℕ} (h : IsRuledSurface E X g)
    (h' : IsRuledSurface E X g') : g = g' := by
  have he : 2 * g = 2 * g' := by exact_mod_cast h.firstBettiNumber_eq.symm.trans h'.firstBettiNumber_eq
  omega

end ComplexGeometry
