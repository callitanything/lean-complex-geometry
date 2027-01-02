module

public import ComplexGeometry.Sheaf.Module.Rank.LocalFrames
import ComplexGeometry.Sheaf.Module.Tuple.TupleProjection
public import ANNS.ChapterIII.LocallyFreeCoherence
public import ComplexGeometry.Sheaf.Coherent.Basic

/-!
# Coherence from finite frames of varying rank
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicModule

open CategoryTheory ANNS.ChapterIII.Coherence

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}

/-- Local frames imply coherence when the structure sheaf is coherent.
The ranks of the frames may depend on the open set. -/
theorem isCoherent_of_freeTuples
    (hr : IsCoherent (SheafOfModules.unit (holomorphicStructureSheaf E X)))
    (h : ∀ x : X, ∃ U : Opens X, x ∈ U ∧
      ∃ (I : Type) (_ : Fintype I) (s : I → onOpen N U), IsFreeTuple s) :
    IsCoherent N := by
  apply (coherent_iff_oka N).mp
  apply coherent_of_cover
  intro x
  obtain ⟨U,hx,I,hI,s,hs⟩ := h x
  have hf : CoherentRing (holomorphicStructureSheaf E X) := (coherent_iff_oka _).mpr hr
  have := hs.isIso_tupleMap
  exact ⟨U,hx,(coherent_freeOn hf U I).of_iso
    ((Slice.realize (holomorphicStructureSheaf E X) U).mapIso (asIso (tupleMap s)))⟩

/-- In particular, a bundle of any fixed finite rank gives a coherent sheaf. -/
theorem HasLocalFrames.isCoherent {r : ℕ} (h : HasLocalFrames N r)
    (hr : IsCoherent (SheafOfModules.unit (holomorphicStructureSheaf E X))) : IsCoherent N :=
  isCoherent_of_freeTuples hr h.freeTuples

end ComplexGeometry.HolomorphicModule
