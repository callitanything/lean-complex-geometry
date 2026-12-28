/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Algebra/Group/DiscontinuousSubgroup.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated
public import TauCeti.Algebra.Module.Submodule.OrbitRelQuotient
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.GroupAction.OfQuotient
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.Algebra.Group.Prod
import TauCeti.Topology.Algebra.Group.Neighborhood

/-!
# Discrete subgroups act properly discontinuously and have infinite index

A discrete subgroup `S` of a topological group `G` meets every compact set of `G` in a finite set:
its inclusion tends to the cocompact filter along the cofinite filter
(`Subgroup.tendsto_coe_cofinite_of_isDiscrete`). Hence `S` acts properly discontinuously on `G` by
left multiplication.
Mathlib proves this from the hypothesis that the inclusion `S → G` tends to the cocompact filter
along the cofinite filter (`Subgroup.properlyDiscontinuousSMul_of_tendsto_cofinite`); this file
records it as an instance for subgroups carrying the discrete topology, and for discrete
submodules of a topological module acting by translation, such as a lattice in a real or complex
vector space.

Conversely, in a Hausdorff group, a subgroup meeting some compact neighbourhood of the identity
in a finite set is discrete (`Subgroup.discreteTopology_iff_finite_inter_of_isCompact`). For a group
with a compact open subgroup `U`, such as the finite adele ring of a number field with its integral
adeles, a subgroup `Γ` is therefore discrete exactly when `Γ ∩ U` is finite.

When a Hausdorff group `G` acts properly on a weakly locally compact space `X`, such as a Lie
group acting on a homogeneous space with compact stabilizers, a subgroup `Γ` of `G` acts properly
discontinuously on `X` exactly when it is discrete
(`Subgroup.properlyDiscontinuousSMul_iff_discreteTopology`). A discrete subgroup is closed, so it
acts properly; conversely the elements of `Γ` carrying a point `x` into a compact neighbourhood of
`x` are finitely many, and they are the points of `Γ` in a compact neighbourhood of the identity,
the preimage of that neighbourhood under the proper orbit map.

A discrete subgroup of finite index in a Hausdorff topological group makes the whole group
discrete (`Subgroup.discreteTopology_iff_of_finiteIndex`). So when the group has no isolated
points, for instance a nonzero real or complex vector space, every discrete subgroup has infinite
index. In particular the orbit space of translation by a discrete submodule, such as a complex
torus `E / L` with `E ≠ 0`, is infinite.

## Main results

* `Subgroup.properlyDiscontinuousSMul_of_discreteTopology`,
  `AddSubgroup.properlyDiscontinuousVAdd_of_discreteTopology`: a discrete subgroup acts properly
  discontinuously on the ambient group.
* `Submodule.properlyDiscontinuousVAdd_of_discreteTopology`: a discrete submodule acts properly
  discontinuously on the ambient module by translation.
* `Subgroup.discreteTopology_iff_finite_inter_of_isCompact`,
  `AddSubgroup.discreteTopology_iff_finite_inter_of_isCompact`: a subgroup of a Hausdorff group is
  discrete exactly when it meets a given compact neighbourhood of the identity in a finite set.
* `Subgroup.properlyDiscontinuousSMul_iff_discreteTopology`: for a proper action of a Hausdorff
  group on a weakly locally compact space, a subgroup acts properly discontinuously exactly when
  it is discrete.
* `Subgroup.infinite_quotient_of_discreteTopology`,
  `AddSubgroup.infinite_quotient_of_discreteTopology`: a discrete subgroup of a Hausdorff group
  without isolated points has infinite index.
* `Submodule.instInfiniteOrbitRelQuotient`: the orbit space of translation by a discrete
  submodule of a Hausdorff topological module without isolated points is infinite.
-/

public section

/-- A discrete subgroup of a topological group acts properly discontinuously on the group by left
multiplication. -/
@[to_additive /-- A discrete additive subgroup of an additive topological group acts properly
discontinuously on the group by translation. -/]
instance Subgroup.properlyDiscontinuousSMul_of_discreteTopology {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (S : Subgroup G) [DiscreteTopology S] :
    ProperlyDiscontinuousSMul S G :=
  S.properlyDiscontinuousSMul_of_tendsto_cofinite <|
    S.tendsto_coe_cofinite_of_isDiscrete <| isDiscrete_iff_discreteTopology.2 ‹_›

/-- A discrete submodule of a topological module acts properly discontinuously on the module by
translation. -/
instance Submodule.properlyDiscontinuousVAdd_of_discreteTopology {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    (p : Submodule R M) [DiscreteTopology p] : ProperlyDiscontinuousVAdd p M :=
  AddSubgroup.properlyDiscontinuousVAdd_of_discreteTopology p.toAddSubgroup
