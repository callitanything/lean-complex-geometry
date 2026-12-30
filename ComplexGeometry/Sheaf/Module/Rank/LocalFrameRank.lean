module

public import ComplexGeometry.Sheaf.Module.Rank.FreeTupleCover
public import ComplexGeometry.Sheaf.Module.Rank.LocalFrames
public import ComplexGeometry.Sheaf.Module.Tuple.TupleFibreBasis

/-!
# Local freeness and fibre dimension from frames of fixed rank
-/

public section

open CategoryTheory Module
open scoped ContDiff Manifold

namespace ComplexGeometry.HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {r : ℕ}

theorem HasLocalFrames.isLocallyFree (h : HasLocalFrames N r) : N.IsLocallyFree :=
  isLocallyFree_of_freeTuples h.freeTuples

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X]

theorem HasLocalFrames.finrank_moduleFibre (h : HasLocalFrames N r) (x : X) :
    finrank ℂ (moduleFibre N x) = r := by
  obtain ⟨U, hx, s, hs⟩ := h x
  simpa using hs.finrank_moduleFibre hx

end ComplexGeometry.HolomorphicModule
