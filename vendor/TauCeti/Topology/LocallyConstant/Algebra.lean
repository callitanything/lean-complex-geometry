/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/LocallyConstant/Algebra.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.DiscreteQuotient
public import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Algebra.BigOperators.Pi

/-!
# Scalar towers and precomposition for locally constant functions

Mathlib equips `LocallyConstant X Y` with the pointwise actions on `Y`. This file
records that the pointwise actions inherit scalar towers and commuting actions from `Y`, which
is what makes `LocallyConstant X N` a target for linear maps out of tensor products such as
`N ⊗[R] M` with its `S`-module structure, and that evaluation commutes with finite sums
(`LocallyConstant.finsetSum_apply`). A finite product of locally constant functions is locally
constant (`IsLocallyConstant.finsetProd`). On a finite discrete space every locally constant
function is a combination of characteristic functions of points (`LocallyConstant.sum_smul_charFn`).

It also packages precomposition with a locally constant map `π : X → Y` as a linear map
`IsLocallyConstant.funLeft` from all functions on `Y` to locally constant functions on `X`, the
analogue of `LinearMap.funLeft`. The typical choice of `π` is the projection of `X` to a discrete
quotient: every locally constant function is pulled back from the discrete quotient by its fibres
(`LocallyConstant.funLeft_lift`). On a discrete space, `LocallyConstant.linearEquivFnOfDiscrete`
identifies `LocallyConstant X M` with `X → M`.
-/

public section

namespace LocallyConstant

variable {X Y A B : Type*} [TopologicalSpace X]

end LocallyConstant

namespace IsLocallyConstant

end IsLocallyConstant

section FunLeft

variable {X Y : Type*} [TopologicalSpace X] {π : X → Y}

/-- Precomposition with a locally constant map `π : X → Y`, as a linear map from all functions on
`Y` to locally constant functions on `X`. -/
def IsLocallyConstant.funLeft (hπ : IsLocallyConstant π) (A M : Type*) [Semiring A]
    [AddCommMonoid M] [Module A M] : (Y → M) →ₗ[A] LocallyConstant X M where
  toFun g := ⟨g ∘ π, hπ.comp g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem IsLocallyConstant.coe_funLeft (hπ : IsLocallyConstant π) (A M : Type*) [Semiring A]
    [AddCommMonoid M] [Module A M] (g : Y → M) : ⇑(hπ.funLeft A M g) = g ∘ π :=
  (rfl)

/-- Precomposition with a surjective locally constant map is injective. -/
theorem IsLocallyConstant.funLeft_injective (hπ : IsLocallyConstant π)
    (hsurj : Function.Surjective π) (A M : Type*) [Semiring A] [AddCommMonoid M] [Module A M] :
    Function.Injective (hπ.funLeft A M) := fun _ _ h ↦
  hsurj.injective_comp_right (by simpa using congrArg DFunLike.coe h)

end FunLeft

namespace LocallyConstant

variable {X M : Type*} [TopologicalSpace X] [DiscreteTopology X]

end LocallyConstant
