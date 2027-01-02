module

public import ComplexGeometry.Surface.Classification.Table.Negative
import ComplexGeometry.Manifold.Modification.FiniteCenterHomology
import ComplexGeometry.Surface.ProjectivePlane.FirstHomology
import ComplexGeometry.Topology.Homology.DegreeOne.HomologyStructure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Separating the negative rows by their first Betti numbers
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

open scoped ENat ProjectivePlane

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- The first integral homology of a rational surface is trivial. -/
theorem IsRationalSurface.subsingleton_firstHomology (h : IsRationalSurface E X) :
    Subsingleton (FirstHomology X) := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ h.1.dimension
  let : IsManifold 𝓘(ℂ,E) ∞ X := h.1.manifold
  let : T2Space X := h.1.hausdorff
  let : ConnectedSpace X := h.1.connected
  obtain ⟨hX,Y,t,c,a,hT,hK,hC,⟨Z,t',c',a',ht,hk,hc,f,g,hf,hg⟩,⟨e⟩⟩ := h
  let := ProjectivePlane.subsingleton_firstHomology
  let : Subsingleton (FirstHomology Y) :=
    (FirstHomology.homeomorphEquiv e.toHomeomorph).injective.subsingleton
  let : Subsingleton (FirstHomology Z) :=
    (hg.bijective_firstHomology_map hX.dimension.ge).injective.subsingleton
  exact (hf.bijective_firstHomology_map hX.dimension.ge).surjective.subsingleton

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- A rational surface has first Betti number zero. -/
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
