/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/LocallyConstant/ConnectedComponents.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Topology.LocallyConstant.Algebra
import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky

/-!
# Functions given by their values on the connected components of a set

A function `φ` on the connected components of a set `s` defines a function on the ambient space,
`TauCeti.componentFun φ`, equal to `φ c` on the component `c` of `s` and to `0` off `s`. It is
additive and homogeneous in `φ`. When `s` is open in a locally connected space, every component
of `s` is open, so `componentFun φ` is locally constant on `s`.

The same holds for a splitting of `s` into two disjoint open pieces `U` and `V`, without passing
through the components: the function equal to `c` on `U` and to `d` on `V` is locally constant on
`s = U ∪ V`.

On the whole of a locally connected space `X` this is an equivalence: a locally constant function
is constant on each connected component, so precomposition with `ConnectedComponents.mk`
identifies the functions on `ConnectedComponents X` with the locally constant functions on `X`
(`LocallyConstant.connectedComponentsLinearEquiv`). Over a division ring `K`, the locally constant
`K`-valued functions therefore form a space whose dimension is the number of connected components
(`LocallyConstant.finrank_eq_natCard_connectedComponents`); both sides are `0` when there are
infinitely many components.

## Main declarations

* `TauCeti.componentFun`: the function equal to `φ c` on the component `c` of `s` and to `0` off
  `s`.
* `TauCeti.isLocallyConstant_componentFun`: on an open set of a locally connected space,
  `componentFun φ` is locally constant.
* `IsLocallyConstant.apply_eq_of_isPreconnected_of_subset`: a function that is locally constant
  on `s` is constant on every preconnected subset of `s`.
* `TauCeti.isLocallyConstant_domRestrict_indicator_add_indicator`: if `s` is the union of disjoint
  open sets `U` and `V`, the function equal to `c` on `U` and to `d` on `V` is locally constant on
  `s`.
* `LocallyConstant.exists_eq_comp_connectedComponentsMk`: a locally constant function factors
  through the connected components.
* `LocallyConstant.connectedComponentsLinearEquiv`: on a locally connected space, the functions on
  the connected components are the locally constant functions.
* `LocallyConstant.finrank_eq_natCard_connectedComponents`: on a locally connected space, the
  locally constant `K`-valued functions have dimension the number of connected components.
* `LocallyConstant.instFiniteDimensional`: on a locally connected space with finitely many
  connected components, for instance a compact one, they form a finite-dimensional space.
-/

public section

namespace TauCeti

open Set

variable {X β : Type*} [TopologicalSpace X] {s : Set X}

end TauCeti

namespace LocallyConstant

variable {X Y : Type*} [TopologicalSpace X]

/-- A locally constant function factors through the connected components: it is constant on each
of them. -/
theorem exists_eq_comp_connectedComponentsMk (f : LocallyConstant X Y) :
    ∃ g : ConnectedComponents X → Y, ⇑f = g ∘ ConnectedComponents.mk := by
  refine ⟨fun C ↦ f C.out, funext fun x ↦ ?_⟩
  -- The chosen representative of the component of `x` lies in the component of `x`.
  have hx : (ConnectedComponents.mk x).out ∈ connectedComponent x :=
    ConnectedComponents.coe_eq_coe'.1 (ConnectedComponents.mk x).out_eq
  exact f.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    mem_connectedComponent hx

variable [LocallyConnectedSpace X] (A M : Type*) [Semiring A] [AddCommMonoid M] [Module A M]

/-- On a locally connected space, whose connected components are open, precomposition with
`ConnectedComponents.mk` identifies the functions on the connected components with the locally
constant functions. -/
noncomputable def connectedComponentsLinearEquiv :
    (ConnectedComponents X → M) ≃ₗ[A] LocallyConstant X M :=
  LinearEquiv.ofBijective
    ((IsLocallyConstant.iff_continuous _).2 ConnectedComponents.continuous_coe |>.funLeft A M)
    ⟨IsLocallyConstant.funLeft_injective _ ConnectedComponents.surjective_coe A M, fun f ↦
      (exists_eq_comp_connectedComponentsMk f).imp fun _ hg ↦ ext fun x ↦ by
        rw [IsLocallyConstant.coe_funLeft]
        exact (congrFun hg x).symm⟩

variable (X) in
/-- **Locally constant functions count connected components.** On a locally connected space, the
locally constant `K`-valued functions form a space whose dimension is the number of connected
components. When there are infinitely many components both sides are `0`. -/
theorem finrank_eq_natCard_connectedComponents (K : Type*) [DivisionRing K] :
    Module.finrank K (LocallyConstant X K) = Nat.card (ConnectedComponents X) := by
  rw [← (connectedComponentsLinearEquiv K K).finrank_eq]
  rcases finite_or_infinite (ConnectedComponents X) with hC | hC
  · have : Fintype (ConnectedComponents X) := Fintype.ofFinite _
    rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
  · rw [Nat.card_eq_zero_of_infinite, Module.finrank, rank_fun_infinite]
    exact Cardinal.toNat_apply_of_aleph0_le (Cardinal.infinite_iff.mp inferInstance)

/-- **Locally constant functions on a locally connected space with finitely many connected
components form a finite-dimensional space**, for instance on a compact locally connected space. -/
instance instFiniteDimensional [Finite (ConnectedComponents X)] (K : Type*) [DivisionRing K] :
    FiniteDimensional K (LocallyConstant X K) :=
  (connectedComponentsLinearEquiv K K).finiteDimensional

end LocallyConstant
