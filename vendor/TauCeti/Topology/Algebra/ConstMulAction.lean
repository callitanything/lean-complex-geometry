/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Algebra/ConstMulAction.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Group.Submonoid.MulAction
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.GroupAction.IterateAct
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

import Mathlib.Topology.Connected.Clopen
import TauCeti.Topology.Compactness.Compact

/-!
# Transfer instances for restricted and properly discontinuous actions

This file records generic instances for actions on a topological space that typeclass search
cannot otherwise reach, and continuity of maps equal to fixed-element scalar actions.
A trivial action, fixing every point, is jointly continuous for any topologies.
A continuous monoid action on a Hausdorff space has closed fixed sets, both of single elements and
of the whole monoid, and a group action with continuous orbit maps on a `T₁` space has closed
point stabilisers. A continuous action of a compact monoid has compact orbits. If every orbit of
a group action is open, then every orbit is also closed, and if a set meets only finitely many
orbits, all closed, then every orbit is open and closed in that set.
Scaling by a nonzero element of a group with zero commutes with taking the frontier.
A submonoid, and hence a subgroup, inherits `ContinuousConstSMul` from
an ambient scalar action, and the `ℕ`-action `IterateMulAct f` of a continuous map is by
continuous maps; and a properly discontinuous action has `Finite` point stabilisers.
It also records that a properly discontinuous scalar family on a nonempty σ-compact space is
countable, and that the translates of a compact set under it form a locally finite family.
Conversely, for a scalar action of a `T₁` topological space `G` with continuous orbit maps, local
finiteness of the translates of any nonempty set forces the topology on `G` to be discrete.
Likewise, a nonempty open set disjoint from all of its nontrivial translates forces the acting
group, with any topology for which the orbit maps are continuous, to be discrete, and on such a
set the orbit projection is an open embedding. More generally, on any open set where it is
injective, the orbit projection is an open partial homeomorphism onto its image.

## Main results

* `TauCeti.continuousSMul_of_forall_smul_eq_self`: a trivial action is jointly continuous.
* `TauCeti.continuousConstSMul_of_smul_apply`: an action on functions `I → S` given by
  `(g • ω) i = ω (g⁻¹ • i)` is by continuous maps for the product topology.
* `Submonoid.continuousConstSMul` and `TauCeti.Subgroup.continuousConstSMul`: continuity
  in the point is inherited by a submonoid, hence by a subgroup.
* `IterateMulAct.continuousConstSMul`: the iterates of a continuous map act by continuous maps.
* `Continuous.properlyDiscontinuousSMul`: proper discontinuity pulls back along a continuous
  equivariant map; in particular (`SubMulAction.properlyDiscontinuousSMul`) it is inherited by
  every invariant subspace.
* `Function.Injective.properlyDiscontinuousSMul`: proper discontinuity pulls back along an
  injective map of acting types that is compatible with the actions.
* `MulActionHom.properlyDiscontinuousSMul`: both at once, proper discontinuity pulls back along a
  continuous map equivariant along an injective map of acting types.
* `Function.Surjective.properlyDiscontinuousSMul`: proper discontinuity pushes forward along a
  surjective map of acting types that is compatible with the actions.
* `TauCeti.properlyDiscontinuousSMul_of_conjAct_smul_eq`: a conjugate `g H g⁻¹` of a
  properly discontinuous subgroup `H` acts properly discontinuously.
* `TauCeti.isOpen_setOf_forall_smul_mem`: under a continuous action of a compact space, the
  points whose whole orbit lies in an open set form an open set.
* `TopologicalSpace.Opens.invariantCore`: the largest invariant open subset of an open set, under
  a continuous action of a compact monoid, together with the restricted action on it.
* `TauCeti.exists_isOpen_forall_smul_mem_subset`: under a continuous action of a compact monoid,
  every neighbourhood of a fixed point contains an invariant open neighbourhood.
* `TauCeti.isCompact_orbit`: every orbit of a continuous action of a compact monoid is compact.
* `TauCeti.isClosed_stabilizer`: the stabilizer of a point with continuous orbit map in a `T₁`
  space is closed.
* `TauCeti.isClosed_orbit_of_forall_isOpen_orbit`: if every orbit of a group action is open,
  then every orbit is closed.
* `TauCeti.isClopen_preimage_val_orbit_of_finite`: if a set meets finitely many orbits, all
  closed, then every orbit is open and closed in the set.
* `TauCeti.frontier_smul₀`: `frontier (c • s) = c • frontier s` for `c ≠ 0`.
* `TauCeti.specializes_iff_orbit_subset_closure_orbit`: in the orbit space of a group acting by
  homeomorphisms, `q ⤳ q'` exactly when the orbit `q'` lies in the closure of the orbit `q`, with
  the additive form `TauCeti.specializes_iff_addOrbit_subset_closure_addOrbit`.
* `TauCeti.finite_stabilizer_of_properlyDiscontinuousSMul`: a properly discontinuous action has
  finite point stabilisers, as an instance rather than as `Set.Finite` of the carrier.
* `TauCeti.countable_of_properlyDiscontinuousSMul`: a properly discontinuous scalar family on a
  nonempty σ-compact space is countable.
* `TauCeti.locallyFinite_smul_of_isCompact`: under a properly discontinuous action on a weakly
  locally compact space, the translates of a compact set form a locally finite family.
* `TauCeti.discreteTopology_of_locallyFinite_smul`: if the translates of a nonempty set under an
  action with continuous orbit maps are locally finite, then the acting group is discrete.
* `TauCeti.isClosed_iUnion_smul_of_isCompact`: the union of the translates of a closed compact set
  under such an action of a group is closed.
* `TauCeti.isOpenEmbedding_quotientMk_domRestrict_of_disjoint_smul`: the orbit projection is an
  open embedding on an open set disjoint from its nontrivial translates.
* `TauCeti.quotientMkOn`: the orbit projection restricted to an open set on which it is
  injective, as an open partial homeomorphism onto its image.
* `TauCeti.discreteTopology_of_disjoint_smul`: the existence of a nonempty such open set makes the
  acting group discrete.
-/

public section

namespace TauCeti

open Topology
open scoped Pointwise

section DisjointTranslates

open Set

variable {G X : Type*} [Group G] [MulAction G X] {U : Set X}

variable [TopologicalSpace X] [ContinuousConstSMul G X]

end DisjointTranslates

section QuotientMkOn

open Set

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [ContinuousConstSMul G X]
  [Nonempty X] {s : Set X} (hs : IsOpen s)
  (hinj : InjOn (Quotient.mk (MulAction.orbitRel G X)) s)

end QuotientMkOn

section DisjointTranslatesAdd

open Set

variable {A X : Type*} [AddGroup A] [AddAction A X] {U : Set X}

variable [TopologicalSpace X] [ContinuousConstVAdd A X]

end DisjointTranslatesAdd

section DiscreteTopology

open Set

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  {U : Set X}

end DiscreteTopology

section LocallyFiniteTranslates

variable {G X : Type*} [TopologicalSpace G] [T1Space G] [TopologicalSpace X] [SMul G X]
  {S : Set X}

end LocallyFiniteTranslates

/-- A submonoid inherits continuity in the point from an ambient continuous action. -/
@[to_additive
  /-- An additive submonoid inherits continuity in the point from an ambient continuous additive
  action. -/]
instance _root_.Submonoid.continuousConstSMul {M X : Type*} [MulOneClass M] [TopologicalSpace X]
    [SMul M X] [ContinuousConstSMul M X] (S : Submonoid M) : ContinuousConstSMul S X :=
  ⟨fun g => by
    simpa only [Submonoid.smul_def] using continuous_const_smul (g : M)⟩

namespace Subgroup

/-- A subgroup inherits continuity in the point from an ambient continuous action. -/
instance continuousConstSMul {G X : Type*} [Group G] [TopologicalSpace X] [SMul G X]
    [ContinuousConstSMul G X] (S : Subgroup G) : ContinuousConstSMul S X :=
  Submonoid.continuousConstSMul S.toSubmonoid

end Subgroup

end TauCeti

namespace SubMulAction

end SubMulAction

namespace TauCeti

section LocallyFinite

open scoped Pointwise

variable {Γ T : Type*} [TopologicalSpace T] [SMul Γ T] [ProperlyDiscontinuousSMul Γ T]
  {S : Set T}

end LocallyFinite

section IsClosedIUnion

open scoped Pointwise

variable {G T : Type*} [TopologicalSpace T] [Group G] [MulAction G T] [ContinuousConstSMul G T]
  [ProperlyDiscontinuousSMul G T] [WeaklyLocallyCompactSpace T] {S : Set T}

end IsClosedIUnion

end TauCeti

namespace TopologicalSpace.Opens

section SMul

variable (G : Type*) {X : Type*} [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [SMul G X] [ContinuousSMul G X]

variable {G}

end SMul

variable {G X : Type*} [Monoid G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]

end TopologicalSpace.Opens

namespace TauCeti

end TauCeti
