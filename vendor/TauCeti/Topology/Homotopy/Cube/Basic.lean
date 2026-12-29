/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Homotopy/Cube/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.PiCurry

/-!
# The cube and its boundary

Mathlib's higher homotopy groups `π_ n X x` are built from generalized loops `Ω^ N X x`,
continuous maps `I^N → X` sending the cube boundary `Cube.boundary N`
(`{y | ∃ i, y i = 0 ∨ y i = 1}`) to the base point. Reasoning about `π_ n` for `n ≥ 2`
needs to know how the cube and, crucially, its *boundary* are connected: the boundary of an
`n`-cube is the topological sphere `S^{n-1}`, which is connected precisely when `n ≥ 2`.
Mathlib records the cube boundary set but proves nothing about its connectivity.

This file supplies that missing input:

* the whole cube `I^N` is path connected (`TauCeti.isPathConnected_cube`);
* its boundary is path connected as soon as the index type has at least two elements
  (`TauCeti.isPathConnected_cubeBoundary`).

It also records how the boundary of a cube with one extra direction splits, mirroring Mathlib's
`Cube.boundary_sum_iff`: a point of `I^(Option N)` is on the boundary exactly when its `none`
coordinate is `0` or `1` or its remaining coordinates are on the boundary of `I^N`
(`Cube.boundary_option_iff`), and likewise for the first coordinate of `I^(Fin (n + 1))`
(`Cube.boundary_fin_succ_iff`). This is how a cube `I × I^N` with a distinguished first direction,
as used for relative homotopy groups, is compared with the absolute cube `I^(Option N)` along
`TauCeti.piOptionEquivProdHomeomorph` (`TauCeti.piOptionEquivProdHomeomorph_symm_mem_boundary`),
or with `I^(Fin (n + 1))` along `TauCeti.cubeSplitHomeomorph`
(`TauCeti.cubeSplitHomeomorph_symm_mem_boundary`).

The resulting path-connectedness declarations expose `JoinedIn` witnesses through their
`.joinedIn` methods, so callers can use the generic connectedness API directly.

The paths are elementary: a coordinate is dragged to `0` along the straight line
`pathTowardZero`, and any boundary point is joined to the corner `0` in two phases that each
keep one coordinate pinned at an endpoint, so the whole journey stays inside the boundary.
The two-element hypothesis is exactly what lets the second phase pin a *different* coordinate
at `0` while releasing the first.

## Main declarations

* `TauCeti.pathTowardZero`: the straight-line path in `I` from `a` to `0`.
* `TauCeti.cubeContraction`: the straight-line homotopy from the corner `0` to the identity; so
  the cube is contractible.
* `TauCeti.cubeLeftHalf`, `TauCeti.cubeRightHalf`: the affine maps of the cube onto its halves
  `tᵢ ≤ 1/2` and `tᵢ ≥ 1/2`, along which `GenLoop.transAt i` concatenates.
* `TauCeti.isPathConnected_cube`: `I^N` is path connected.
* `TauCeti.zero_mem_cubeBoundary`: the corner `0` lies on the boundary.
* `TauCeti.cubeBoundarySetoid`: the equivalence relation identifying all boundary points, whose
  quotient is the cube modulo its boundary.
* `TauCeti.isPathConnected_cubeBoundary`: for `[Nontrivial N]`, `Cube.boundary N` is path
  connected.
* `Cube.boundary_option_iff`, `Cube.boundary_fin_succ_iff`, `Cube.boundary_fin_two_iff`: the
  boundaries of `I^(Option N)`, `I^(Fin (n + 1))`, and `I^(Fin 2)`.
* `Cube.vecCons_comp_mem_boundary`: a reparametrization `(s, t) ↦ (g s, t)` of the square with
  `g 0 = 0` and `g 1 = 1` sends the boundary into the boundary.
* `Cube.append_mem_boundary_iff`, `Cube.preimage_appendHomeomorph_boundary`: the boundary of
  `I^(Fin (m + n))` is `∂Iᵐ × Iⁿ ∪ Iᵐ × ∂Iⁿ`.
* `Cube.snoc_mem_boundary_iff`: appending a last coordinate lands on the boundary of the cube
  exactly when the first coordinates or the last one do.
* `Cube.dense_boundary`: for an infinite index set the boundary of `I^N` is dense.
* `Cube.boundary_eq_empty`: the boundary of the cube over an empty index type is empty.
* `Cube.update_mem_boundary`: changing an endpoint coordinate of a boundary point to an endpoint
  value stays on the boundary.
* `TauCeti.piOptionEquivProdHomeomorph_symm_mem_boundary`: a point of `I × I^N` whose first
  coordinate is `0` or `1`, or whose second lies on the boundary of `I^N`, is sent to the boundary
  of `I^(Option N)`.
* `TauCeti.Cube.prodBoundary`: the boundary of the cube `I × I^N`, matching the boundary of
  `I^(Option N)` by `TauCeti.piOptionEquivProdHomeomorph_mem_prodBoundary_iff`.
* `TauCeti.squareBoundary`, `TauCeti.squareBoundary_eq_preimage_cubeBoundary`,
  `TauCeti.isClosed_squareBoundary`: the four sides of the unit square `I × I`, identified with
  `Cube.boundary (Fin 2)`.
* `TauCeti.Cube.update_mem_prodBoundary`: changing a coordinate of the second component of a
  boundary point of `I × I^N`, keeping its endpoint values, stays on the boundary.
* `GenLoop.ofProd`: a map `I × I^N → X` taking the value `x` on `TauCeti.Cube.prodBoundary N`,
  read as a generalized loop in `Ω^ (Option N) X x`; conversely
  `GenLoop.apply_symm_of_mem_prodBoundary` evaluates such a loop on that boundary.
* `TauCeti.cubeSplitHomeomorph`: the homeomorphism `I^(Fin (n + 1)) ≃ₜ I × I^(Fin n)` splitting
  off the first coordinate, matching the boundaries by
  `TauCeti.cubeSplitHomeomorph_mem_prodBoundary_iff`.
-/

public section

open scoped Topology unitInterval in
/-- A point of the cube `I^(Option N)` lies on its boundary exactly when its `none` coordinate is
`0` or `1`, or its remaining coordinates lie on the boundary of `I^N`. -/
theorem Cube.boundary_option_iff {N : Type*} {y : I^(Option N)} :
    y ∈ Cube.boundary (Option N) ↔
      (y none = 0 ∨ y none = 1) ∨ (fun k => y (some k)) ∈ Cube.boundary N := by
  constructor
  · rintro ⟨_ | k, hk⟩
    exacts [Or.inl hk, Or.inr ⟨k, hk⟩]
  · rintro (h | ⟨k, hk⟩)
    exacts [⟨none, h⟩, ⟨some k, hk⟩]

open scoped Topology unitInterval in
/-- The cube over an empty index type is a point, and its boundary is empty. -/
@[simp]
theorem Cube.boundary_eq_empty {N : Type*} [IsEmpty N] : Cube.boundary N = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ ↦ isEmptyElim i

open scoped Topology unitInterval in
/-- **The boundary of a cube indexed by an infinite set is dense.** -/
theorem Cube.dense_boundary (N : Type*) [Infinite N] : Dense (Cube.boundary N) := fun y ↦ by
  -- A basic open set constrains only finitely many coordinates, so it meets the boundary through
  -- a free coordinate set to `0`.
  rw [mem_closure_iff]
  intro U hU hyU
  obtain ⟨s, u, hu, hsU⟩ := isOpen_pi_iff.1 hU y hyU
  classical
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset s
  refine ⟨Function.update y i 0, hsU fun a ha ↦ ?_, i, Or.inl (by simp)⟩
  rw [Function.update_of_ne (by rintro rfl; exact hi (Finset.mem_coe.1 ha))]
  exact (hu a ha).2

namespace TauCeti

open scoped Topology Topology.Homotopy
open unitInterval

variable {N : Type*}

/-- The boundary of the cube `I × I^N`: the points whose first coordinate is `0` or `1`, or whose
second coordinate lies on the boundary of `I^N`. -/
def Cube.prodBoundary (N : Type*) : Set (I × I^N) :=
  {y | (y.1 = 0 ∨ y.1 = 1) ∨ y.2 ∈ Cube.boundary N}

@[simp]
theorem Cube.mem_prodBoundary_iff {y : I × I^N} :
    y ∈ Cube.prodBoundary N ↔ (y.1 = 0 ∨ y.1 = 1) ∨ y.2 ∈ Cube.boundary N :=
  Iff.rfl

theorem Cube.mk_zero_mem_prodBoundary (t : I^N) : ((0, t) : I × I^N) ∈ Cube.prodBoundary N :=
  .inl (.inl rfl)

theorem Cube.mk_mem_prodBoundary {s : I} {t : I^N} (h : s = 1 ∨ t ∈ Cube.boundary N) :
    ((s, t) : I × I^N) ∈ Cube.prodBoundary N :=
  h.elim (fun hs => .inl (.inr hs)) .inr

/-- `TauCeti.piOptionEquivProdHomeomorph` identifies the boundary of `I^(Option N)` with the
boundary of `I × I^N`. -/
theorem piOptionEquivProdHomeomorph_mem_prodBoundary_iff {y : I^(Option N)} :
    piOptionEquivProdHomeomorph (fun _ => I) y ∈ Cube.prodBoundary N ↔
      y ∈ Cube.boundary (Option N) := by
  simp [Cube.boundary_option_iff]

/-- A point on the boundary of `I × I^N` corresponds to a point on the boundary of
`I^(Option N)`. -/
theorem piOptionEquivProdHomeomorph_symm_mem_boundary {y : I × I^N}
    (h : y ∈ Cube.prodBoundary N) :
    (piOptionEquivProdHomeomorph fun _ : Option N => I).symm y ∈ Cube.boundary (Option N) :=
  piOptionEquivProdHomeomorph_mem_prodBoundary_iff.1 (by rwa [Homeomorph.apply_symm_apply])

/-- The straight-line homotopy from the zero vertex to the identity on a standard cube. -/
def cubeContraction (N : Type*) :
    ContinuousMap.Homotopy (ContinuousMap.const (N → I) (fun _ ↦ 0))
      (ContinuousMap.id (N → I)) where
  toFun p i := Set.Icc.convexComb 0 (p.2 i) p.1
  continuous_toFun := by
    apply continuous_pi
    intro i
    have hc : Continuous (fun p : I × (N → I) ↦ ((0 : I), p.2 i, p.1)) := by fun_prop
    exact Set.Icc.continuous_convexComb_prod.comp hc
  map_zero_left := by intro x; ext i; simp
  map_one_left := by intro x; ext i; simp

/-- The cube `I^N` is contractible, by the straight-line contraction onto its corner `0`. -/
instance (N : Type*) : ContractibleSpace (N → I) :=
  (contractible_iff_id_nullhomotopic _).2 ⟨fun _ ↦ 0, ⟨(cubeContraction N).symm⟩⟩

section Halves

variable [DecidableEq N]

end Halves

/-- The corner `0` lies on the boundary of the cube (any coordinate is `0`). -/
theorem zero_mem_cubeBoundary [Nonempty N] : (0 : I^N) ∈ Cube.boundary N :=
  ⟨Classical.arbitrary N, Or.inl rfl⟩

section Paths

variable [DecidableEq N]

end Paths

end TauCeti
