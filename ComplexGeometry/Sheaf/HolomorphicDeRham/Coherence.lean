module

public import ComplexGeometry.Sheaf.HolomorphicDeRham.Global
public import ComplexGeometry.Sheaf.HolomorphicDeRham.LocalFrame
public import ComplexGeometry.Sheaf.Module.Rank.FreeTupleCoherent
public import ComplexGeometry.Sheaf.Coherent.CartanSerre

/-!
# Coherence of the cotangent sheaf and finiteness of global one-forms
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
  [FiniteDimensional ℂ E] [T2Space X]

variable (E X)

/-- The coordinate frames give coherence in any finite dimension. -/
theorem isCoherent : IsCoherent (cotangent E X) := by
  apply HolomorphicModule.isCoherent_of_freeTuples (isCoherent_structureSheaf E X)
  intro x
  obtain ⟨U,hx,s,hs⟩ := exists_isFreeTuple (E := E) x
  exact ⟨U,hx,_,inferInstance,s,hs⟩

/-- On a compact complex manifold, all holomorphic one-forms form a
finite-dimensional space, without imposing closedness. -/
theorem finiteDimensional_holomorphicOneForms [CompactSpace X] :
    FiniteDimensional ℂ (holomorphicOneForms E X) := by
  have := (isCoherent E X).finiteDimensional_cohomology 0
  exact Module.Finite.equiv (cohomologyZero E X)

end ComplexGeometry.HolomorphicDeRham
