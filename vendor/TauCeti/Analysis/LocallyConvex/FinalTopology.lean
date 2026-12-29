/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/LocallyConvex/FinalTopology.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Analysis.RCLike.Basic

/-!
# Final locally convex topologies

Given linear maps from a family of topological real vector spaces into a real vector space,
`finalLocallyConvexTopology` is the finest locally convex real vector topology making them
continuous. The source topologies need not themselves be vector topologies. No separation or
injectivity assumption is imposed; in particular, this construction does not assert Hausdorffness.

A linear map out of this topology into a locally convex space is continuous exactly when its
composites with the generating maps are continuous. When the source spaces are topological additive
groups, a seminorm on the target is continuous for the final locally convex topology if and only if
its composites with all generating maps are continuous
(`TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff`). Hence, when the source spaces are
barrelled, so is the final locally convex topology
(`TauCeti.FinalLocallyConvexTopology.barrelledSpace`): a lower semicontinuous seminorm on `F`
restricts along each generating map to a lower semicontinuous, hence continuous, seminorm.

When a scalar action `R` on `F` is distributive and commutes with real scalars, each generator is
`R`-equivariant, and constant `R`-scalar multiplication is continuous on each source, constant
`R`-scalar multiplication is also continuous on the target
(`TauCeti.FinalLocallyConvexTopology.continuousConstSMul`); for `ℝ` or `ℂ` (`RCLike R`),
`RCLike.continuousSMul_of_continuousConstSMul` upgrades this to joint continuity of scalar
multiplication (`TauCeti.FinalLocallyConvexTopology.continuousSMul`). More precisely, over
`ℝ` or `ℂ` scalar multiplication is jointly continuous exactly when multiplication by `RCLike.I`
composed with each generating map is continuous
(`TauCeti.FinalLocallyConvexTopology.continuousSMul_rclike_iff`).

The comparison criterion permits replacing the generating family by another family through finite
sums of continuous factorizations. This allows partition-of-unity decompositions when comparing
chart-generated test-section topologies with fixed-support inductive limits.

The construction and universal-property proof generalize Mathlib's
`TestFunction.topologicalSpace` and `TestFunction.continuous_iff_continuous_comp` from a particular
family of fixed-support inclusions to an arbitrary family of linear maps. They use the same
infimum of locally convex vector topologies, not the final topology of topological spaces.
-/

public section

noncomputable section

open TopologicalSpace

namespace TauCeti

variable {ι : Type*} {E : ι → Type*} {F : Type*}
  [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
  [AddCommGroup F] [Module ℝ F]

/-- The finest locally convex real vector topology making all the linear maps `f i` continuous.
This need not be the final topology in the category of topological spaces. -/
@[instance_reducible]
def finalLocallyConvexTopology (f : ∀ i, E i →ₗ[ℝ] F) : TopologicalSpace F :=
  sInf {t : TopologicalSpace F |
    (⨆ i, coinduced (f i) inferInstance) ≤ t ∧
    @IsTopologicalAddGroup F t _ ∧ @ContinuousSMul ℝ F _ _ t ∧
    @LocallyConvexSpace ℝ F _ _ _ _ t}

namespace FinalLocallyConvexTopology

variable (f : ∀ i, E i →ₗ[ℝ] F)

instance : @IsTopologicalAddGroup F (finalLocallyConvexTopology f) _ :=
  isTopologicalAddGroup_sInf fun _ ⟨_, ht, _, _⟩ ↦ ht

instance : @ContinuousSMul ℝ F _ _ (finalLocallyConvexTopology f) :=
  continuousSMul_sInf fun _ ⟨_, _, ht, _⟩ ↦ ht

instance : @LocallyConvexSpace ℝ F _ _ _ _ (finalLocallyConvexTopology f) :=
  .sInf fun _ ⟨_, _, _, ht⟩ ↦ ht

/-- Every generating map is continuous for the final locally convex topology. -/
@[fun_prop]
theorem continuous (i : ι) :
    @Continuous (E i) F inferInstance (finalLocallyConvexTopology f) (f i) := by
  apply continuous_iff_coinduced_le.2
  exact le_trans (le_iSup (fun j ↦ coinduced (f j) inferInstance) i)
    (le_sInf fun _ ⟨ht, _⟩ ↦ ht)

/-- A locally convex real vector topology is coarser than the final topology exactly when it
makes every generating map continuous. Topologies are ordered in Lean by reverse fineness. -/
theorem le_iff (t : TopologicalSpace F) [@IsTopologicalAddGroup F t _]
    [@ContinuousSMul ℝ F _ _ t] [@LocallyConvexSpace ℝ F _ _ _ _ t] :
    finalLocallyConvexTopology f ≤ t ↔ ∀ i, @Continuous (E i) F inferInstance t (f i) := by
  constructor
  · intro h i
    exact continuous_iff_coinduced_le.2
      ((continuous_iff_coinduced_le.1 (continuous f i)).trans h)
  · intro h
    exact sInf_le ⟨iSup_le fun i ↦ continuous_iff_coinduced_le.1 (h i),
      inferInstance, inferInstance, inferInstance⟩

section UniversalProperty

variable {G : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G]

variable {𝕜 : Type*} [Semiring 𝕜] [Algebra ℝ 𝕜]
  [Module 𝕜 F] [IsScalarTower ℝ 𝕜 F] [Module 𝕜 G] [IsScalarTower ℝ 𝕜 G]

/-- The universal property of the final locally convex topology, for linear maps over an
ℝ-algebra into locally convex real topological vector spaces. -/
theorem continuous_iff_continuous_comp (g : F →ₗ[𝕜] G) :
    @Continuous F G (finalLocallyConvexTopology f) inferInstance g ↔
      ∀ i, Continuous (g ∘ f i) := by
  simp_rw [← g.coe_restrictScalars ℝ]
  have : @IsTopologicalAddGroup F (induced (g.restrictScalars ℝ) inferInstance) _ :=
    isTopologicalAddGroup_induced (g.restrictScalars ℝ)
  have : @ContinuousSMul ℝ F _ _ (induced (g.restrictScalars ℝ) inferInstance) :=
    continuousSMul_induced (g.restrictScalars ℝ)
  have : @LocallyConvexSpace ℝ F _ _ _ _ (induced (g.restrictScalars ℝ) inferInstance) :=
    .induced (g.restrictScalars ℝ)
  rw [continuous_iff_le_induced, le_iff]
  simp only [continuous_induced_rng]

end UniversalProperty

variable {κ : Type*} {H : κ → Type*} [∀ j, AddCommGroup (H j)]
  [∀ j, Module ℝ (H j)] [∀ j, TopologicalSpace (H j)]

section SMul

end SMul

end FinalLocallyConvexTopology

end TauCeti
