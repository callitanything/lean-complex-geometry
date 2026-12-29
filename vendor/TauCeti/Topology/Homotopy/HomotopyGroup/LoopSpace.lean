/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Homotopy/HomotopyGroup/LoopSpace.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Topology.Homotopy.GenLoop.Loop
public import TauCeti.Topology.Homotopy.HomotopyGroup.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
import TauCeti.Topology.PathComponent
public import TauCeti.Topology.Homotopy.GenLoop.Homotopic
import TauCeti.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# The loop-space shift for higher homotopy groups

`GenLoop.homotopic_iff_joined` identifies homotopy of generalized loops relative to the cube
boundary with path connectedness in `Ω^ N X x`. The payoff, proved here, is that *any*
homeomorphism between generalized-loop spaces preserves and reflects homotopy, hence descends to
a bijection of homotopy groups. Two of Mathlib's homeomorphisms are then put to work.

* `GenLoop.congr`, reindexing the cube along an equivalence `M ≃ N` of index types, gives
  `HomotopyGroup.congrEquiv` and its multiplicative form.
* `GenLoop.genLoopGenLoopEquiv : Ω^ M (Ω^ N X x) const ≃ₜ Ω^ (M ⊕ N) X x`, currying a cube in
  `M ⊕ N` directions into an `M`-cube of `N`-cubes, gives the **loop-space shift**
  `π_M (Ω^ N X x) ≃* π_(M ⊕ N) X x`. Specialised to `N` a singleton and Mathlib's loop space
  `Ω X x = Path x x`, this is the classical `π_(n + 1)(Ω X) ≅ π_(n + 2)(X)`.

Read on the quotient instead of on representatives, the same correspondence is a statement
about path components: `HomotopyGroup N X x` is the set of path components of `Ω^ N X x`. For
`N` a singleton this says that two loops at `x` are joined in `Ω X x` exactly when they are
homotopic, so the path components of `Ω X x` are the fundamental group of `X` at `x`.

Multiplicativity is checked by hand in both cases: the product on `HomotopyGroup N X x` is
computed by `HomotopyGroup.mul_spec` as the class of a concatenation `GenLoop.transAt i` in an
arbitrary cube direction `i`, and both homeomorphisms carry a concatenation in direction `i` to a
concatenation in the matching direction.

## Main declarations

* `Homeomorph.genLoopHomotopic_iff`: a homeomorphism of generalized-loop spaces preserves and
  reflects homotopy.
* `HomotopyGroup.congrEquiv`, `HomotopyGroup.congrMulEquiv`: reindexing the cube directions
  along `M ≃ N`, natural in the space by `HomotopyGroup.map_congrEquiv` and
  `HomotopyGroup.map_eq_congrEquiv_symm_comp`.
* `HomotopyGroup.zerothHomotopyEquiv`: **`π_N(X, x)` is the set of path components of
  `Ω^ N X x`**, with `Path.joined_iff_homotopic` its one-dimensional form and
  `HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup` the degree-zero shift
  `π_0(Ω X) ≅ π_1(X)`.
* `HomotopyGroup.loopSpaceEquiv`, `HomotopyGroup.loopSpaceMulEquiv`: **the loop-space shift
  `π_M (Ω^ N X x) const ≃* π_(M ⊕ N) X x`.**
* `HomotopyGroup.piLoopSpaceMulEquiv`, `HomotopyGroup.pathLoopSpaceMulEquiv`: its `π_n` forms,
  the latter for Mathlib's loop space `Ω X x`.
* `HomotopyGroup.pathLoopSpaceMulEquiv_mk_eq_genLoopLoopHomeomorph`: the shift sends the class of
  a family of loops `γ` to the class of the cube `GenLoop.genLoopLoopHomeomorph x _ γ`, whose last
  coordinate is the loop parameter.
* `HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv`: its degree-one form
  `π₁(Ω X x, refl x) ≃* π₂(X, x)`, with the fundamental group of the loop space. It sends the
  class of a double loop `β` to the class of its square `GenLoop.fromDoubleLoop β`
  (`HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv_fromPath_mk`), and every element of `π₂(X, x)`
  arises this way (`HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv_fromPath_mk_surjective`).
* `HomotopyGroup.mul_comm_pathLoopSpace`: the homotopy groups `π_(m + 1)(Ω X, refl x)` of the
  loop space are commutative, including the fundamental group.
* `TauCeti.zerothHomotopyDoubleLoopSpaceEquiv`: the path components of the double loop space
  `Ω (Ω X x) (Path.refl x)` are the elements of `π₂(X, x)`.
* `TauCeti.pathConnectedSpace_genLoop_iff`, `TauCeti.simplyConnectedSpace_genLoop_iff`: the space
  `Ω^ N X x` is path connected exactly when `π_N(X, x)` is trivial, and `Ω^ (Fin n) X x` is simply
  connected exactly when `π_n(X, x)` and `π_(n + 1)(X, x)` are trivial.

## References

The loop-space shift is the cubical form of the standard isomorphism
`π_n(Ω X) ≅ π_(n + 1)(X)`; see Hatcher, *Algebraic Topology*, Section 4.1.
-/

public section

open scoped unitInterval Topology Topology.Homotopy
open Topology.Homotopy

section

open HomotopyGroup

variable {M N X : Type*} [TopologicalSpace X] {x : X}

namespace HomotopyGroup

/-! ### Reindexing the cube directions -/

/-- An equivalence `M ≃ N` of index types reindexes the cube directions, and so identifies the
homotopy groups indexed by `M` and by `N`. -/
def congrEquiv (e : M ≃ N) : HomotopyGroup M X x ≃ HomotopyGroup N X x :=
  Quotient.congr (GenLoop.congr x e).toEquiv fun _ _ =>
    (Homeomorph.genLoopHomotopic_iff _).symm

@[simp]
theorem congrEquiv_mk (e : M ≃ N) (p : Ω^ M X x) :
    congrEquiv e (⟦p⟧ : HomotopyGroup M X x) = ⟦GenLoop.congr x e p⟧ :=
  by rw [congrEquiv.eq_1]; rfl

/-- Reindexing the cube directions commutes with the maps induced by based continuous maps. -/
@[simp]
theorem map_congrEquiv {Y : Type*} [TopologicalSpace Y] {y : Y} (f : C(X, Y)) (hf : f x = y)
    (e : M ≃ N) (a : HomotopyGroup M X x) :
    map f hf (congrEquiv e a) = congrEquiv e (map f hf a) := by
  induction a using Quotient.inductionOn
  rw [congrEquiv_mk, map_mk, map_mk, congrEquiv_mk, GenLoop.congr_map]

end HomotopyGroup

/-! ### Homotopy groups as path components of the loop space -/

namespace HomotopyGroup

end HomotopyGroup

/-- The inverse of Mathlib's homeomorphism `Ω^ N X x ≃ₜ X` for empty `N` sends a point to the
constant zero-dimensional generalized loop at it. -/
@[simp]
theorem genLoopHomeoOfIsEmpty_symm_apply [IsEmpty N] (c : X) (t : I^N) :
    (genLoopHomeoOfIsEmpty N x).symm c t = c :=
  rfl

/-- Mathlib's bijection between the homotopy group indexed by an empty type and the path
components of `X` sends the class of a zero-dimensional generalized loop to the path component of
its value. -/
@[simp]
theorem homotopyGroupEquivZerothHomotopyOfIsEmpty_mk [IsEmpty N] (p : Ω^ N X x) :
    homotopyGroupEquivZerothHomotopyOfIsEmpty N x (⟦p⟧ : HomotopyGroup N X x) =
      ZerothHomotopy.mk (p 0) :=
  rfl

/-- The image under a based map of the class of a zero-dimensional generalized loop is the path
component of the image of its value. -/
theorem homotopyGroupEquivZerothHomotopyOfIsEmpty_map_mk [IsEmpty N] {Y : Type*}
    [TopologicalSpace Y] {y : Y} (f : C(X, Y)) (hf : f x = y) (p : Ω^ N X x) :
    homotopyGroupEquivZerothHomotopyOfIsEmpty N y (map f hf (⟦p⟧ : HomotopyGroup N X x)) =
      ZerothHomotopy.mk (f (p 0)) := by
  rw [map_mk, homotopyGroupEquivZerothHomotopyOfIsEmpty_mk, GenLoop.map_apply]

namespace HomotopyGroup

/-! ### The loop-space shift -/

end HomotopyGroup

section Natural

variable {Y : Type*} [TopologicalSpace Y] {y : Y}

end Natural

end

namespace TauCeti

open HomotopyGroup

variable {X : Type*} [TopologicalSpace X]

end TauCeti
