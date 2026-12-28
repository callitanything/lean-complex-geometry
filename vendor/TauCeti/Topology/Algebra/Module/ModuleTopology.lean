/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Algebra/Module/ModuleTopology.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Algebra.Algebra.Equiv
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Maps.Strict.Module
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Module topology in coordinates and presentations

The module topology on a module with a basis over a Hausdorff topological semiring is Hausdorff.
Its basis coordinates give a continuous injection into a product of copies of the scalars; the
basis may be infinite.

For a module over a topological semiring with a finite basis, the module topology is the
coordinate topology through that basis. This identifies the canonical topology used on quadratic
spaces and their endomorphisms with a finite product of copies of the scalars. In particular, over
a Hausdorff locally compact division ring equipped with a topological semiring structure, the
module topology of a finite-dimensional space is Hausdorff and locally compact; every subspace of
a module with the module topology is closed; over σ-compact (respectively second-countable) scalars
it is σ-compact (respectively second countable). No norm or
completeness hypothesis on the scalars is needed.

Separation of the scalars cannot be dropped from the Hausdorff and closed-subspace statements:
over a semiring with the indiscrete topology, the module topology of every module is indiscrete
(`IndiscreteTopology.of_continuousSMul`), so `IsModuleTopology` on its own does not replace the
separation of the scalars.

Without a basis, any linear equivalence between modules with the module topology is a continuous
linear equivalence (`LinearEquiv.toContinuousLinearEquivOfIsModuleTopology`), and a tensor product
`M ⊗[𝕜] N` carrying the `𝕜`-module topology (equipped by default on opening
`TauCeti.ModuleTopology`) is a topological additive group
(`TauCeti.instIsTopologicalAddGroupTensorProductOfIsModuleTopology`). The module topology
on `M` is the quotient topology along any linear surjection `q : F → M` from a module with its
module topology (`LinearMap.quotKerContinuousLinearEquivOfSurjective`), so any two presentations of
an untopologised module from modules with the module topology induce topologically isomorphic
quotients (`LinearMap.presentationContinuousLinearEquiv`), and `moduleTopology A M` is Hausdorff
exactly when `ker q` is closed (`TauCeti.t2Space_moduleTopology_iff_isClosed_ker`). Finally, a
linear map out of a module with the module topology is strict whenever its range carries the module
topology for the subspace topology (`LinearMap.isStrictMap_of_isModuleTopology_range`).

A submodule with a linear retraction carries the module topology as its subspace topology
(`IsModuleTopology.submodule_of_retraction`); over a division ring every subspace does
(`IsModuleTopology.instSubmodule`).

Restriction of scalars along a finite algebra carrying the module topology preserves the
module topology (`IsModuleTopology.restrictScalars`). No finiteness of the module is needed.
In a finite module with the module topology, the multiples `I • M` of an open ideal `I` of the
scalars form an open submodule (`IsModuleTopology.isOpen_smul_top`).
Over finite index types, matrices with entries in a module with the module topology carry the
module topology (`IsModuleTopology.instMatrix`).

Every `R`-linear endomorphism and automorphism acts continuously on a module carrying its
`R`-module topology (`TauCeti.instContinuousConstSMulLinearMapOfIsModuleTopology`,
`TauCeti.instContinuousConstSMulLinearEquivOfIsModuleTopology`).

A family `f : X → (M →ₗ[R] N)` of linear maps out of a finite module `M` with its module topology,
into a topological module `N`, is jointly continuous on `X × M` exactly when each orbit map
`x ↦ f x m` is continuous, and it suffices to check this on a finite generating family or one
equipped with dual coordinates (`IsModuleTopology.continuous_linearMap_apply_iff`,
`IsModuleTopology.continuous_linearMap_apply_iff_of_span_eq_top`,
`IsModuleTopology.continuous_linearMap_apply_of_sum_dual_smul_eq`,
`IsModuleTopology.continuous_linearMap_apply_iff_of_projective`). When `N` is finite projective
with its module topology, continuity into `N` is continuity against all linear functionals
(`IsModuleTopology.continuous_iff_forall_dual`), so joint continuity on finite projective modules is
continuity of every matrix coefficient `x ↦ φ (f x m)`
(`IsModuleTopology.continuous_linearMap_apply_iff_forall_dual_of_projective`). When `M` and `N` have
finite bases and their module topologies, this is continuity of the basis coordinates or matrices of
the `f x` (`TauCeti.ModuleTopology.continuous_linearMap_apply_iff_continuous_repr`,
`TauCeti.ModuleTopology.continuous_linearMap_apply_iff_continuous_toMatrix`). Joint continuity
is how continuity of a Galois representation is defined.

The basis-dependent API is grouped in `TauCeti.ModuleTopology`, alongside Mathlib's
organizational `ModuleTopology` namespace.
-/

public section

namespace IsModuleTopology

section JointContinuity

variable {R M N X ι : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalSemiring R]
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsModuleTopology R M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N] [ContinuousAdd N] [ContinuousSMul R N]
  [TopologicalSpace X]

end JointContinuity

section ProjectiveJointContinuity

end ProjectiveJointContinuity

end IsModuleTopology

namespace LinearEquiv

variable {R M N : Type*} [Semiring R] [TopologicalSpace R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M] [IsModuleTopology R M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N] [IsModuleTopology R N]

/-- Any linear equivalence between modules carrying the module topology is a continuous linear
equivalence. -/
def toContinuousLinearEquivOfIsModuleTopology (e : M ≃ₗ[R] N) : M ≃L[R] N :=
  let _ : ContinuousAdd M := IsModuleTopology.toContinuousAdd R M
  let _ : ContinuousAdd N := IsModuleTopology.toContinuousAdd R N
  { e with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }

/-- `LinearEquiv.toContinuousLinearEquivOfIsModuleTopology` has the same underlying function. -/
@[simp]
theorem coe_toContinuousLinearEquivOfIsModuleTopology (e : M ≃ₗ[R] N) :
    ⇑e.toContinuousLinearEquivOfIsModuleTopology = e := (rfl)

end LinearEquiv

namespace AlgEquiv

variable {R A B : Type*} [CommSemiring R] [TopologicalSpace R]
  [Semiring A] [Algebra R A] [TopologicalSpace A] [IsModuleTopology R A] [CompactSpace A]
  [Semiring B] [Algebra R B] [TopologicalSpace B] [ContinuousAdd B] [ContinuousSMul R B]
  [T2Space B]

end AlgEquiv

namespace LinearMap

section Surjective

variable {R M N : Type*} [Ring R] [TopologicalSpace R]
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsModuleTopology R M]
  [AddCommGroup N] [Module R N] [TopologicalSpace N] [IsModuleTopology R N]

end Surjective

section Presentation

variable {R F₁ F₂ M : Type*} [Ring R] [TopologicalSpace R]
  [AddCommGroup F₁] [Module R F₁] [TopologicalSpace F₁] [IsModuleTopology R F₁]
  [AddCommGroup F₂] [Module R F₂] [TopologicalSpace F₂] [IsModuleTopology R F₂]
  [AddCommGroup M] [Module R M]

end Presentation

end LinearMap

namespace TauCeti

namespace ModuleTopology

variable {K V ι : Type*} [Semiring K] [TopologicalSpace K] [IsTopologicalSemiring K]
  [AddCommMonoid V] [Module K V] [TopologicalSpace V] [IsModuleTopology K V]

variable [Finite ι]

section Repr

variable {R M N X ι κ : Type*} [Semiring R] [TopologicalSpace R] [IsTopologicalSemiring R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M] [IsModuleTopology R M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N] [IsModuleTopology R N]
  [TopologicalSpace X] [Finite ι] [Finite κ]

end Repr

section toMatrix

variable {R M N X ι κ : Type*} [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M] [IsModuleTopology R M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N] [IsModuleTopology R N]
  [TopologicalSpace X] [Fintype ι] [DecidableEq ι] [Finite κ]

end toMatrix

end ModuleTopology

variable {K V : Type*} [DivisionRing K] [TopologicalSpace K] [IsTopologicalSemiring K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A tensor product `M ⊗[𝕜] N` carrying the `𝕜`-module topology is a topological additive group;
unlike `IsModuleTopology.isTopologicalAddGroup`, this can be an instance because `𝕜` appears in the
type `TensorProduct 𝕜 M N`. -/
instance instIsTopologicalAddGroupTensorProductOfIsModuleTopology
    {𝕜 M N : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N] [Module 𝕜 N]
    [TopologicalSpace (TensorProduct 𝕜 M N)] [IsModuleTopology 𝕜 (TensorProduct 𝕜 M N)] :
    IsTopologicalAddGroup (TensorProduct 𝕜 M N) :=
  IsModuleTopology.isTopologicalAddGroup 𝕜 (TensorProduct 𝕜 M N)

section ContinuousConstSMul

variable {R V : Type*} [Semiring R] [TopologicalSpace R]
  [AddCommMonoid V] [Module R V] [TopologicalSpace V] [IsModuleTopology R V]

end ContinuousConstSMul

end TauCeti

section
open scoped TensorProduct

namespace TauCeti.ModuleTopology

variable {𝕜 M N : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜]
  [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N] [Module 𝕜 N]

-- Scoped in `TauCeti.ModuleTopology` so `open scoped TensorProduct` stays unambiguous in `TauCeti`.
/-- Scoped default topology on `M ⊗[𝕜] N`, given by `moduleTopology 𝕜 (M ⊗[𝕜] N)`. -/
scoped instance instTopologicalSpaceTensorProduct : TopologicalSpace (M ⊗[𝕜] N) :=
  moduleTopology 𝕜 (M ⊗[𝕜] N)

/-- Under the scoped default topology `TauCeti.ModuleTopology`, `M ⊗[𝕜] N` carries the `𝕜`-module
topology. -/
scoped instance instIsModuleTopologyTensorProduct : IsModuleTopology 𝕜 (M ⊗[𝕜] N) := ⟨rfl⟩

end TauCeti.ModuleTopology

end
