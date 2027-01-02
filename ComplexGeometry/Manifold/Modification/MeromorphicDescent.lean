module

import ComplexGeometry.Manifold.Modification.LocalFractions
import ComplexGeometry.Manifold.Meromorphic.DescendQuotient
import ComplexGeometry.LineBundle.Meromorphic.DetectPullback
public import ComplexGeometry.Manifold.Meromorphic.Pullback
public import ComplexGeometry.Manifold.Modification.FiniteCenterModification
import ComplexGeometry.LineBundle.Meromorphic.ReducedPencil

/-!
# Meromorphic descent over a finite center
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsModificationOffFinite

open Module LineCocycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X Y : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  {p : X → Y} (hp : IsModificationOffFinite E p)
  [ConnectedSpace X] (d : 2 ≤ finrank ℂ E)

include d

/-- Local Hartogs descent of a fraction uses a common multiplier in the dual
line. Injectivity of a single germ on the source identifies the pullback. -/
theorem meromorphicPullback_bijective :
    Bijective (meromorphicFunctions.pullback hp.holomorphic hp.surjective) := by
  let : ConnectedSpace Y := hp.surjective.connectedSpace hp.holomorphic.continuous
  refine ⟨meromorphicFunctions.pullback_injective _ _,?_⟩
  intro u
  obtain ⟨L,s,t,ht,rfl,_⟩ := exists_reduced_sections u
  obtain ⟨f,hf⟩ := meromorphicFunctions.exists_of_dense_quotient hp.holomorphic.continuous
    hp.surjective ht (hp.exists_local_fraction d s t ht)
  obtain ⟨a,b,hr,he⟩ := hf (Classical.arbitrary Y)
  exact ⟨f,eq_meromorphicQuotient_of_pullback s t ht hp.holomorphic hp.surjective
    (meromorphicFunctions.isPullback_pullback hp.holomorphic hp.surjective f) hr he⟩

/-- The isomorphism of meromorphic function fields is the usual pullback. -/
def meromorphicEquiv (hd : 2 ≤ finrank ℂ E) :
    meromorphicFunctions E Y ≃ₐ[ℂ] meromorphicFunctions E X :=
  AlgEquiv.ofBijective _ (hp.meromorphicPullback_bijective hd)

theorem meromorphicEquiv_apply (u : meromorphicFunctions E Y) :
    hp.meromorphicEquiv d u = meromorphicFunctions.pullback hp.holomorphic hp.surjective u :=
  rfl

include hp in
theorem algebraicDimension_eq :
    algebraicDimension E X = algebraicDimension E Y := by
  let e := hp.meromorphicEquiv d
  exact le_antisymm (trdeg_le_of_injective e.symm.toAlgHom e.symm.injective)
    (trdeg_le_of_injective e.toAlgHom e.injective)

end ComplexGeometry.IsModificationOffFinite
