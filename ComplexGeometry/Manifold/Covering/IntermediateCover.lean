module

import ComplexGeometry.Topology.Covering.Quotient.NormalQuotient
import ComplexGeometry.Topology.GroupAction.Proper.ProperQuotient
import ComplexGeometry.Topology.Map.LocalHomeomorphism.FiniteFibers
import ComplexGeometry.Topology.Covering.Deck.CoverTower
public import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Covering.Quotient
import ComplexGeometry.Manifold.Covering.Lift.LocalLift
import ComplexGeometry.Topology.Covering.Quotient.IntermediateQuotient

/-!
# Finite intermediate covers of a compact manifold

Every finite-index subgroup of the group of a quotient covering gives a
compact intermediate manifold. The degree is the subgroup index.
-/

public section

open Function Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

universe u

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {X : Type u} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(𝕜, E) ∞ X]
  [T2Space X] [LocallyCompactSpace X] [ConnectedSpace X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [T2Space Y] [CompactSpace Y]
  {G : Type*} [Group G] [MulAction G X] {p : X → Y}

theorem exists_compact_intermediate_cover (hc : IsQuotientCoveringMap p G)
    (hp : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ p) (H : Subgroup G) (hi : H.FiniteIndex) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : ChartedSpace E Z)
      (_ : IsManifold 𝓘(𝕜, E) ∞ Z) (q : X → Z) (f : Z → Y),
      T2Space Z ∧ CompactSpace Z ∧ ConnectedSpace Z ∧ f ∘ q = p ∧
        IsQuotientCoveringMap q H ∧ IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ q ∧
        Surjective f ∧ IsCoveringMap f ∧ IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ f ∧
        (∀ y, Nat.card {z // f z = y} = H.index) ∧
        (H.Normal → IsQuotientCoveringMap f (deck f)) := by
  let : IsCancelSMul G X := hc.isCancelSMul
  let : ContinuousConstSMul G X := hc.toContinuousConstSMul
  let : ProperlyDiscontinuousSMul G X := properlyDiscontinuousSMul_of_quotient_covering hc
  let : ContMDiffConstSMul 𝓘(𝕜, E) ∞ H X := ⟨fun g ↦
    (isLocalDiffeomorph_of_lift hp hp (continuous_const_smul g)
      (funext fun _ ↦ hc.map_smul g.val)).contMDiff⟩
  let Z := MulAction.orbitRel.Quotient H X
  let q : X → Z := orbitProjection H
  have hq : IsQuotientCoveringMap q H :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have hqd : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ q := isLocalDiffeomorph_orbitProjection H
  obtain ⟨f, he, hs, hcard⟩ := exists_quotient_factor_of_subgroup hc H
  have hf : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ f :=
    isLocalDiffeomorph_of_comp_surjective_localDiffeomorph hqd hq.surjective (he.symm ▸ hp)
  have hd := Nat.pos_of_ne_zero (Subgroup.finiteIndex_iff.mp hi)
  have hcon := hq.surjective.connectedSpace hq.continuous
  refine ⟨Z, inferInstance, inferInstance, inferInstance, q, f, inferInstance,
    compactSpace_of_constant_card hf.isLocalHomeomorph hd hcard, hcon, he, hq, hqd, hs,
    isCoveringMap_of_constant_card hf.isLocalHomeomorph hd hcard, hf, hcard, ?_⟩
  intro hn
  exact isQuotientCoveringMap_of_deck_transitive hf.isLocalHomeomorph hs
    (deck_transitive_of_normal_quotient hc H he)

end ComplexGeometry
