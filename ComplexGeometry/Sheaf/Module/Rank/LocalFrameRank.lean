module

import ComplexGeometry.Sheaf.Module.Rank.FreeTupleCover
public import ComplexGeometry.Sheaf.Module.Rank.LocalFrames
import ComplexGeometry.Sheaf.Module.Tuple.TupleFiberBasis
public import ComplexGeometry.Sheaf.Module.Local.ModuleFiber
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-!
# Local freeness and fiber dimension from frames of fixed rank
-/

public section

open CategoryTheory Module
open scoped ContDiff Manifold

namespace ComplexGeometry.HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {r : ℕ}

/-- Fixed finite frames give local freeness without a manifold or separation assumption. -/
theorem HasLocalFrames.isLocallyFree (h : HasLocalFrames N r) : N.IsLocallyFree :=
  isLocallyFree_of_freeTuples h.freeTuples

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- On a finite-dimensional complex manifold, each fiber has the common frame rank. -/
theorem HasLocalFrames.finrank_moduleFiber (h : HasLocalFrames N r) (x : X) :
    finrank ℂ (moduleFiber N x) = r := by
  obtain ⟨U, hx, s, hs⟩ := h x
  simpa using hs.finrank_moduleFiber hx

end ComplexGeometry.HolomorphicModule
