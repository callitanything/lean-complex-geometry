module

import ComplexGeometry.Sheaf.HolomorphicDeRham.Expansion
import ComplexGeometry.Sheaf.Module.Coordinates.TupleLocalTest
import ComplexGeometry.Sheaf.Module.Rank.LocalFrameRank
public import ComplexGeometry.Sheaf.HolomorphicDeRham.Coordinates
public import ComplexGeometry.Sheaf.Module.Local.ModuleFiber
public import ComplexGeometry.Sheaf.Module.Rank.LocalFrames
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-!
# Local freeness and rank of the holomorphic cotangent sheaf
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicDeRham

open CategoryTheory Opposite Module

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U V : Opens X} {x : X}
  {I : Type} [Fintype I] (e : Basis I ℂ E)
  {a : X}

variable [FiniteDimensional ℂ E]

/-- The coordinate covectors give an actual frame of the module sheaf. -/
theorem isFreeTuple_frame (a : X) :
    HolomorphicModule.IsFreeTuple (N := cotangent E X) (U := chartOpen E a) (frame e a) := by
  apply HolomorphicModule.isFreeTuple_of_locally_bijective
  intro x hx
  refine ⟨chartOpen E a,hx,fun V h _ ↦ ?_⟩
  exact (expansionEquiv e h).bijective

theorem exists_isFreeTuple (x : X) :
    ∃ (U : Opens X) (_ : x ∈ U) (s : Fin (finrank ℂ E) → HolomorphicModule.onOpen (cotangent E X) U),
      HolomorphicModule.IsFreeTuple s :=
  ⟨_,mem_chartOpen_self E x,_,isFreeTuple_frame (finBasis ℂ E) x⟩

variable (E X)

/-- The holomorphic cotangent sheaf has rank equal to the complex dimension. -/
theorem hasLocalFrames :
    HolomorphicModule.HasLocalFrames (cotangent E X) (finrank ℂ E) :=
  fun x ↦ by
    obtain ⟨U, hx, s, hs⟩ := exists_isFreeTuple (E := E) x
    exact ⟨U, hx, s, hs⟩

theorem isLocallyFree : (cotangent E X).IsLocallyFree :=
  (hasLocalFrames E X).isLocallyFree

variable {X}

theorem finrank_moduleFiber (x : X) :
    finrank ℂ (moduleFiber (cotangent E X) x) = finrank ℂ E :=
  (hasLocalFrames E X).finrank_moduleFiber x

end ComplexGeometry.HolomorphicDeRham
