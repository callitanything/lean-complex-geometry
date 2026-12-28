/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Immersion/NormalSpace/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Topology.Algebra.Module.Quotient
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Quotient normal spaces of immersions

For an immersion `f : M → N` and `x : M`, the normal space is the ambient tangent space
`T_{f x} N` modulo the range of the differential `mfderiv I J f x`
(`Manifold.IsImmersion.NormalSpace`). This quotient is intrinsic: it needs no metric or choice of
complementary subspace. The normal spaces are indexed by the source point, so two sheets of an
immersion through one image point keep separate normal spaces. They are the fibres of the
quotient normal bundle `f*TN / df(TM)`.

The differential of an immersion of positive smoothness has a continuous left inverse, so it
restricts to a continuous linear equivalence onto `Manifold.IsImmersion.tangentRange`
(`Manifold.IsImmersion.tangentSpaceEquivTangentRange`), its range is closed, and the normal space
is Hausdorff. In finite dimensions it has the expected codimension
(`Manifold.IsImmersion.finrank_normalSpace`, `Manifold.IsImmersion.finrank_normalSpace_eq_one`).
The quotient map `Manifold.IsImmersion.normalClass` characterizes exactly which
ambient tangent vectors represent zero normal vectors, so the differential and the normal projection
are exact at `T_{f x} N` (`Manifold.IsImmersion.exact_mfderiv_normalClass`). With
`Manifold.IsImmersion.mfderiv_injective` and `Manifold.IsImmersion.normalClass_surjective` this
gives the short exact sequence `0 → T_x M → T_{f x} N → N_x → 0`. Linear and continuous linear maps
vanishing on the tangent range descend to the normal space (`Manifold.IsImmersion.normalLift`,
`Manifold.IsImmersion.normalLiftL`), uniquely.

An ambient tangent equivalence carrying one tangent range onto another induces an equivalence of
normal spaces (`Manifold.IsImmersion.normalSpaceEquivOfMapTangentRange`). A continuous linear
map out of the ambient tangent space whose kernel is exactly the tangent range identifies the
normal space with any target of the same dimension
(`Manifold.IsImmersion.normalSpaceEquivOfKer`).

The normal spaces of a bundled smooth embedding `f` are those of its underlying immersion,
`f.isImmersion.NormalSpace`.

For comparison, J. M. Lee, *Introduction to Smooth Manifolds*, second edition, defines the normal
bundle of an embedded submanifold of `ℝⁿ` by orthogonal complements, before Theorem 6.24. The
quotient here is the metric-free analogue of that construction, defined for any immersion.
-/

public section

open scoped Manifold ContDiff

namespace Manifold.IsImmersion

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} {f : M → N}

/-- The tangent subspace of the ambient manifold determined by a positive-regularity immersion
at `x`: the range of the differential, regarded as a linear map of tangent spaces. -/
@[expose] noncomputable def tangentRange (_hf : IsImmersion I J n f) (x : M) (_hn : n ≠ 0) :
    Submodule 𝕜 (TangentSpace J (f x)) :=
  (mfderiv I J f x).toLinearMap.range

/-- An ambient tangent vector is tangent to the immersion precisely when it is a differential
image. -/
@[simp]
theorem mem_tangentRange_iff (hf : IsImmersion I J n f) (x : M) (hn : n ≠ 0)
    (v : TangentSpace J (f x)) :
    v ∈ hf.tangentRange x hn ↔ ∃ u : TangentSpace I x, mfderiv I J f x u = v :=
  Iff.rfl

/-- The normal space of an immersion at `x`: ambient tangent vectors modulo the image of the
differential at `x`. -/
@[expose]
noncomputable def NormalSpace (hf : IsImmersion I J n f) (x : M) (hn : n ≠ 0) : Type _ :=
  TangentSpace J (f x) ⧸ hf.tangentRange x hn

/-- The tangent range is closed because the differential of an immersion has a continuous
left inverse. -/
theorem isClosed_tangentRange (hf : IsImmersion I J n f) (x : M) (hn : n ≠ 0) :
    IsClosed (hf.tangentRange x hn : Set (TangentSpace J (f x))) := by
  -- `tangentRange` is the linear range, whose carrier is the set range of `mfderiv`.
  change IsClosed (Set.range (mfderiv I J f x))
  exact ContinuousLinearMap.HasLeftInverse.isClosed_range
    (isDiffImmersionAt_iff.mp (hf.isDiffImmersionAt hn x))

noncomputable instance instAddCommGroupNormalSpace (hf : IsImmersion I J n f) (x : M)
    (hn : n ≠ 0) : AddCommGroup (hf.NormalSpace x hn) :=
  inferInstanceAs (AddCommGroup (TangentSpace J (f x) ⧸ hf.tangentRange x hn))

noncomputable instance instModuleNormalSpace (hf : IsImmersion I J n f) (x : M) (hn : n ≠ 0) :
    Module 𝕜 (hf.NormalSpace x hn) :=
  inferInstanceAs (Module 𝕜 (TangentSpace J (f x) ⧸ hf.tangentRange x hn))

noncomputable instance instTopologicalSpaceNormalSpace (hf : IsImmersion I J n f) (x : M)
    (hn : n ≠ 0) : TopologicalSpace (hf.NormalSpace x hn) :=
  inferInstanceAs (TopologicalSpace (TangentSpace J (f x) ⧸ hf.tangentRange x hn))

instance instIsTopologicalAddGroupNormalSpace (hf : IsImmersion I J n f) (x : M) (hn : n ≠ 0) :
    IsTopologicalAddGroup (hf.NormalSpace x hn) :=
  inferInstanceAs (IsTopologicalAddGroup (TangentSpace J (f x) ⧸ hf.tangentRange x hn))

instance instContinuousSMulNormalSpace (hf : IsImmersion I J n f) (x : M) (hn : n ≠ 0) :
    ContinuousSMul 𝕜 (hf.NormalSpace x hn) :=
  inferInstanceAs (ContinuousSMul 𝕜 (TangentSpace J (f x) ⧸ hf.tangentRange x hn))

/-- Project an ambient tangent vector to its normal class. -/
noncomputable def normalClass (hf : IsImmersion I J n f) (x : M) (hn : n ≠ 0) :
    TangentSpace J (f x) →ₗ[𝕜] hf.NormalSpace x hn :=
  (hf.tangentRange x hn).mkQ

/-- The normal-class map is the linear quotient map by the tangent range. -/
theorem normalClass_def (hf : IsImmersion I J n f) (x : M) (hn : n ≠ 0) :
    hf.normalClass x hn = (hf.tangentRange x hn).mkQ := (rfl)

/-- Every normal vector has an ambient tangent representative. -/
theorem normalClass_surjective (hf : IsImmersion I J n f) (x : M) (hn : n ≠ 0) :
    Function.Surjective (hf.normalClass x hn) :=
  (hf.tangentRange x hn).mkQ_surjective

/-- An ambient tangent vector has zero normal class precisely when it is tangent to the image. -/
@[simp]
theorem normalClass_eq_zero_iff (hf : IsImmersion I J n f) (x : M) (hn : n ≠ 0)
    (v : TangentSpace J (f x)) :
    hf.normalClass x hn v = 0 ↔ v ∈ hf.tangentRange x hn :=
  Submodule.Quotient.mk_eq_zero (hf.tangentRange x hn)

/-- The differential of the immersion has zero normal class. -/
@[simp]
theorem normalClass_mfderiv (hf : IsImmersion I J n f) (x : M) (hn : n ≠ 0)
    (v : TangentSpace I x) :
    hf.normalClass x hn (mfderiv I J f x v) = 0 :=
  (hf.normalClass_eq_zero_iff x hn _).2 ⟨v, rfl⟩

/-- Two ambient tangent vectors represent the same normal vector exactly when their difference
is tangent to the immersion. -/
@[simp]
theorem normalClass_eq_iff (hf : IsImmersion I J n f) (x : M) (hn : n ≠ 0)
    (v w : TangentSpace J (f x)) :
    hf.normalClass x hn v = hf.normalClass x hn w ↔ v - w ∈ hf.tangentRange x hn :=
  Submodule.Quotient.eq (hf.tangentRange x hn)

section Equiv

variable {E' F' : Type*}
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {H' G' : Type*} [TopologicalSpace H'] [TopologicalSpace G']
  {I' : ModelWithCorners 𝕜 E' H'} {J' : ModelWithCorners 𝕜 F' G'}
  {M' N' : Type*}
  [TopologicalSpace M'] [ChartedSpace H' M']
  [TopologicalSpace N'] [ChartedSpace G' N']
  {m : ℕ∞ω} {f' : M' → N'}

end Equiv

section KerEquiv

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
  [FiniteDimensional 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V]
  [T2Space V]

end KerEquiv

end Manifold.IsImmersion
