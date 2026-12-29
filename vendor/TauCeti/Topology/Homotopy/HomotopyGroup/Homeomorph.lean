/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Homotopy/HomotopyGroup/Homeomorph.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.Map

/-!
# Higher homotopy groups are homeomorphism invariants

The functoriality API in `TauCeti.Topology.Homotopy.HomotopyGroup.Map` records the map
`HomotopyGroup.map` on homotopy classes induced by a based continuous map (a monoid
homomorphism `HomotopyGroup.mapHom` in positive dimensions), but it stops short of packaging a
homeomorphism as an *isomorphism* of homotopy groups. This file supplies that: a homeomorphism
`e : X ≃ₜ Y` induces an equivalence `π_N(X, x) ≃ π_N(Y, e x)` in every dimension, and a group
isomorphism `π_N(X, x) ≃* π_N(Y, e x)` in positive dimensions, and more generally the versions
sending `x` to any `y` with `e x = y`.

The forward and inverse application lemmas characterize these equivalences as
`HomotopyGroup.map` for `e` and `e.symm`, respectively.

Transporting a homotopy-group computation across a homeomorphism is the dimension-`N` analogue of
`FundamentalGroup.homeomorphMulEquiv`.

## Main declarations

* `HomotopyGroup.homeomorphEquivOfEq`: `π_N(X, x) ≃ π_N(Y, y)` from `e : X ≃ₜ Y` with
  `e x = y`.
* `HomotopyGroup.homeomorphEquiv`: `π_N(X, x) ≃ π_N(Y, e x)`.
* `HomotopyGroup.homeomorphMulEquivOfEq`: the positive-dimensional group isomorphism
  `π_N(X, x) ≃* π_N(Y, y)`.
* `HomotopyGroup.homeomorphMulEquiv`: `π_N(X, x) ≃* π_N(Y, e x)`.
* `HomotopyGroup.map_eq_comp_of_isEmbedding`: the map induced by an embedding factors through
  the homeomorphism of its source with its range.
-/

public section

open scoped unitInterval Topology Topology.Homotopy

namespace HomotopyGroup

variable {N X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {x : X} {y : Y}

/-- A homeomorphism `e : X ≃ₜ Y` carrying `x` to `y` induces an equivalence of homotopy groups
`π_N(X, x) ≃ π_N(Y, y)`. The forward map is `HomotopyGroup.map` of `e`; the inverse is
`HomotopyGroup.map` of `e.symm`. This holds in every dimension `N`. -/
@[expose] noncomputable def homeomorphEquivOfEq (e : X ≃ₜ Y) (h : e x = y) :
    HomotopyGroup N X x ≃ HomotopyGroup N Y y where
  toFun := map ⟨e, e.continuous⟩ h
  invFun := map ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_eq.mpr h.symm)
  left_inv a :=
    map_map_of_comp_eq_id ⟨e.symm, e.symm.continuous⟩ ⟨e, e.continuous⟩ h
      (e.symm_apply_eq.mpr h.symm)
      (ContinuousMap.ext fun t => e.symm_apply_apply t) a
  right_inv b :=
    map_map_of_comp_eq_id ⟨e, e.continuous⟩ ⟨e.symm, e.symm.continuous⟩
      (e.symm_apply_eq.mpr h.symm) h
      (ContinuousMap.ext fun t => e.apply_symm_apply t) b

/-- A homeomorphism `e : X ≃ₜ Y` induces an equivalence of homotopy groups
`π_N(X, x) ≃ π_N(Y, e x)`, in every dimension `N`. -/
@[expose] noncomputable def homeomorphEquiv (e : X ≃ₜ Y) (x : X) :
    HomotopyGroup N X x ≃ HomotopyGroup N Y (e x) :=
  homeomorphEquivOfEq e rfl

end HomotopyGroup
