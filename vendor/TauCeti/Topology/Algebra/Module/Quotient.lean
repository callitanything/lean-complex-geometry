/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Algebra/Module/Quotient.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import TauCeti.Algebra.Module.Submodule.OrbitRelQuotient
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.Finiteness.Prod

/-!
# Quotients of topological modules

A continuous linear equivalence carrying one submodule onto another induces a continuous
linear equivalence of their quotients. This is the topological version of Mathlib's
`Submodule.Quotient.equiv`, and allows quotient fibres to be transported between coordinates.
`Submodule.quotientProdContEquiv` identifies the quotient by a product submodule with
the product of the two quotient topological modules.

The quotient of a topological module by an open submodule is discrete; in particular the quotient
of a discrete topological module by any submodule is discrete, since in a discrete module every
submodule is open. Consequently only finitely many submodules `L ≤ P` contain `U ⊓ P` and lie in a
compact set, for an open submodule `U` (`Submodule.finite_setOf_inf_le_le_subset`): their images
in the discrete quotient by `U` lie in a finite set and determine them.

Mathlib's `QuotientAddGroup.discreteTopology` is the statement for the quotient of a topological
additive group by an *open* subgroup, and supplies the whole proof; because it is a theorem
rather than an instance (Mathlib notes that `IsOpen` would have to be a class for that), instance
search cannot use it, so this file records it for `M ⧸ p` as a theorem, and the discrete case as
an instance. This is the same bridge from `QuotientAddGroup` to `Submodule.Quotient` that
Mathlib's own `Submodule.isTopologicalAddGroup_quotient` and `Submodule.t3_quotient_of_isClosed`
provide.

The orbit space `AddAction.orbitRel.Quotient p M` of translation by a submodule, the standard
carrier for quotients such as complex tori, is second countable when `M` is
(`Submodule.instSecondCountableTopologyOrbitRelQuotient`), by Mathlib's
`ContinuousConstVAdd.secondCountableTopology`. It is a topological additive group when `M` is
(`Submodule.instIsTopologicalAddGroupOrbitRelQuotient`), and it is isomorphic to `M ⧸ p` as a
topological additive group (`Submodule.orbitRelQuotientContinuousAddEquiv`). The map of orbit
spaces induced by a continuous semilinear map is continuous
(`Submodule.continuous_orbitRelQuotientMap`).
-/

public section

namespace Submodule

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [SeparatelyContinuousAdd M] [AddCommGroup N] [Module R N] [TopologicalSpace N]
  [SeparatelyContinuousAdd N]

end Submodule

namespace Submodule.Quotient

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [SeparatelyContinuousAdd M]

end Submodule.Quotient

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [SeparatelyContinuousAdd M]

end Submodule

namespace ContinuousLinearEquiv

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [AddCommGroup N] [Module R N] [TopologicalSpace N]

/-- A continuous linear equivalence carrying `P` onto `Q` induces a continuous linear
equivalence of the quotient topological modules. -/
def quotientEquiv (e : M ≃L[R] N) (P : Submodule R M) (Q : Submodule R N)
    (h : P.map e.toLinearMap = Q) : (M ⧸ P) ≃L[R] (N ⧸ Q) where
  __ := Submodule.Quotient.equiv P Q e.toLinearEquiv h
  continuous_toFun := P.isQuotientMap_mkQL.continuous_iff.mpr (by
    convert Q.mkQL.continuous.comp e.continuous using 1
    funext x
    simp)
  continuous_invFun := Q.isQuotientMap_mkQL.continuous_iff.mpr (by
    convert P.mkQL.continuous.comp e.symm.continuous using 1
    funext x
    simp)

/-- The induced quotient equivalence sends the class of `x` to the class of `e x`. -/
@[simp]
theorem quotientEquiv_mk (e : M ≃L[R] N) (P : Submodule R M) (Q : Submodule R N)
    (h : P.map e.toLinearMap = Q) (x : M) :
    e.quotientEquiv P Q h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (e x) := by
  simp [quotientEquiv]

end ContinuousLinearEquiv
