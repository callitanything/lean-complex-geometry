module

public import ComplexGeometry.Sheaf.HolomorphicDeRham.Expansion
public import ComplexGeometry.Sheaf.Module.Coordinates.TupleLocalTest
public import ComplexGeometry.Sheaf.Module.Rank.FreeTupleCover
public import ComplexGeometry.Sheaf.Module.Tuple.TupleFibreBasis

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

theorem isLocallyFree : (cotangent E X).IsLocallyFree := by
  apply HolomorphicModule.isLocallyFree_of_freeTuples
  intro x
  obtain ⟨U,hx,s,hs⟩ := exists_isFreeTuple (E := E) x
  exact ⟨U,hx,_,inferInstance,s,hs⟩

variable {X}

theorem finrank_moduleFibre (x : X) :
    finrank ℂ (moduleFibre (cotangent E X) x) = finrank ℂ E := by
  simpa using (isFreeTuple_frame (finBasis ℂ E) x).finrank_moduleFibre (mem_chartOpen_self E x)

end ComplexGeometry.HolomorphicDeRham
