/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/CWComplex/Classical/Skeleton/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Path
public import TauCeti.Topology.UnitInterval

/-!
# Skeletal objects of relative CW complexes

The stages of a relative CW complex's skeletal filtration, bundled as topological spaces.
Characteristic-map lemmas describe their continuity on the closed unit ball (bundled as
`TauCeti.cellMap`, and for a `1`-cell as the path `TauCeti.cellPath` between its end points in the
`0`-skeleton, or `TauCeti.cellPathIn` with values in the complex), how open cells sit outside the
lower skeleton, how their coordinates are unique, and how cells account for points in consecutive
skeleta, so that a map sends `skeletonLT C (n + 1)` into a set exactly when it does so on
`skeletonLT C n` and on the closed `n`-cells (`TauCeti.mapsTo_skeletonLT_succ_iff`). The cells of
dimension below `n + 1` are the `n`-cells and those of dimension below `n`
(`TauCeti.cellLtSuccEquiv`). Every point of the complex lies in some skeleton above any given
level, which gives induction principles over the skeleta (`TauCeti.forall_mem_skeletonLT_of_map`,
`TauCeti.forall_mem_complex_of_map`). A finite-dimensional complex is equal to its skeleta from
some stage on (`TauCeti.exists_skeletonLT_eq_complex`). With a single `0`-cell, the `0`-skeleton is
the base together with that point (`TauCeti.skeletonLT_one_eq_insert`); the centre of a `0`-cell is
a point of the `0`-skeleton (`TauCeti.zeroCellCenter`). A subset of the `0`-skeleton is closed
exactly when its trace on the base is
(`TauCeti.isClosed_iff_isClosed_inter_base_of_subset_skeletonLT_one`), so a map from a preconnected
space into the `0`-skeleton cannot leave such a subset whose complement there is also closed
(`TauCeti.forall_mem_of_subset_skeletonLT_one`). The preimages of the skeleta under a map into the
ambient space form an increasing filtration (`TauCeti.preimageSkeleton`), carried along any map over
a map of bases that preserves the skeleta (`TauCeti.mapsTo_preimageSkeleton_of_mapsTo_skeletonLT`).

The mathematical source is Hatcher, *Algebraic Topology*, Section 2.2.
-/

public section

open Metric Set Topology Topology.RelCWComplex

universe w

namespace TauCeti

variable {X : Type w} [TopologicalSpace X]
  {D : Set X} {C : Set X} [RelCWComplex C D]

/-- The characteristic map of an `n`-cell is continuous on the closed unit ball, as a map out of
the subtype. -/
lemma continuous_map_closedBall {n : ℕ} (j : cell C n) :
    Continuous fun y : closedBall (0 : Fin n → ℝ) 1 ↦ map n j y :=
  (continuousOn n j).comp_continuous continuous_subtypeVal fun y ↦ y.property

/-- The characteristic map of an `n`-cell, as a continuous map from the closed unit ball of
`Fin n → ℝ` into the complex. -/
def cellMap {n : ℕ} (j : cell C n) : C(closedBall (0 : Fin n → ℝ) 1, C) :=
  ⟨fun y ↦ ⟨map n j y, closedCell_subset_complex n j ⟨y, y.property, rfl⟩⟩,
    (continuous_map_closedBall j).subtype_mk _⟩

/-- The value of `TauCeti.cellMap` as a point of the complex. -/
lemma cellMap_apply {n : ℕ} (j : cell C n) (y : closedBall (0 : Fin n → ℝ) 1) :
    cellMap j y = ⟨map n j y, closedCell_subset_complex n j ⟨y, y.property, rfl⟩⟩ :=
  (rfl)

/-- The value of `TauCeti.cellMap` in the ambient space is the characteristic map. -/
@[simp]
lemma coe_cellMap_apply {n : ℕ} (j : cell C n) (y : closedBall (0 : Fin n → ℝ) 1) :
    (cellMap j y : X) = map n j y :=
  (rfl)

/-- The frontier of an `m`-cell misses every open `n`-cell with `m ≤ n`: it lies in the base and in
open cells of dimension below `m`. -/
lemma disjoint_cellFrontier_openCell {m n : ℕ} (hmn : m ≤ n) {i : cell C m} {j : cell C n} :
    Disjoint (cellFrontier m i) (openCell n j) := by
  obtain ⟨I, hI⟩ := cellFrontier_subset_finite_openCell m i
  refine Disjoint.mono_left hI (disjoint_union_left.2 ⟨(disjointBase n j).symm, ?_⟩)
  simp_rw [disjoint_iUnion₂_left]
  exact fun k hk l _ ↦ disjoint_openCell_of_ne fun h ↦ (hk.trans_le hmn).ne (Sigma.mk.inj_iff.1 h).1

/-- A point of the closed unit ball and a point of the open unit ball with the same image under
characteristic maps of `n`-cells come from the same cell and are equal. -/
lemma map_eq_map_iff {n : ℕ} {i j : cell C n} {y z : Fin n → ℝ} (hy : ‖y‖ ≤ 1)
    (hz : ‖z‖ < 1) : map n i y = map n j z ↔ i = j ∧ y = z := by
  refine ⟨fun h ↦ ?_, fun ⟨hij, hyz⟩ ↦ hij ▸ hyz ▸ rfl⟩
  have hzj : map n j z ∈ openCell n j := ⟨z, mem_ball_zero_iff.2 hz, rfl⟩
  rcases hy.lt_or_eq with hy | hy
  · obtain rfl : i = j := by
      by_contra hne
      exact (disjoint_openCell_of_ne (by simpa using hne)).ne_of_mem
        ⟨y, mem_ball_zero_iff.2 hy, rfl⟩ hzj h
    refine ⟨rfl, (map n i).injOn ?_ ?_ h⟩ <;> rw [source_eq] <;> simpa
  -- On the unit sphere `χᵢ` lands in the cell frontier, which misses the open cell of `j`.
  exact ((disjoint_cellFrontier_openCell le_rfl).notMem_of_mem_left
    ⟨y, mem_sphere_zero_iff_norm.2 hy, rfl⟩ (h ▸ hzj)).elim

variable [T2Space X] (C)

/-- The `n`-th stage of the skeletal filtration, as an object of `TopCat`. -/
abbrev skeletonObj (n : ℕ) : TopCat.{w} := TopCat.of (skeletonLT C (n : ℕ∞) : Set X)

/-- If there are no cells of dimension at least `n`, the stage `skeletonLT C n` is the
whole relative CW complex, including its base. -/
lemma skeletonLT_eq_complex_of_isEmpty_cell (n : ℕ)
    (hn : ∀ m, n ≤ m → IsEmpty (cell C m)) :
    (skeletonLT C (n : ℕ∞) : Set X) = C := by
  refine Set.Subset.antisymm (skeletonLT C _).subset_complex ?_
  conv_lhs => rw [← union_iUnion_openCell_eq_complex (C := C)]
  refine Set.union_subset (skeletonLT C _).base_subset ?_
  refine Set.iUnion_subset fun m ↦ Set.iUnion_subset fun j ↦ ?_
  have hm : m < n := by
    by_contra h
    exact (hn m (Nat.le_of_not_gt h)).false j
  exact (openCell_subset_skeletonLT m j).trans
    (skeletonLT_mono (by exact_mod_cast hm))

variable {C}

/-- The characteristic map of an `n`-cell sends the open unit ball into its open cell, which is
disjoint from `skeletonLT C n`. -/
lemma map_notMem_skeletonLT {n : ℕ} (j : cell C n) {y : Fin n → ℝ} (hy : ‖y‖ < 1) :
    map n j y ∉ (skeletonLT C (n : ℕ∞) : Set X) := fun h ↦
  (disjoint_skeletonLT_openCell le_rfl).notMem_of_mem_left h ⟨y, mem_ball_zero_iff.2 hy, rfl⟩

/-- The characteristic map of an `n`-cell sends the unit sphere into `skeletonLT C n`. -/
lemma map_mem_skeletonLT_of_norm_eq_one {n : ℕ} (j : cell C n) {y : Fin n → ℝ} (hy : ‖y‖ = 1) :
    map n j y ∈ (skeletonLT C (n : ℕ∞) : Set X) :=
  cellFrontier_subset_skeletonLT n j ⟨y, mem_sphere_zero_iff_norm.2 hy, rfl⟩

/-- The characteristic map of a closed `n`-cell lands in the `(n + 1)`-skeleton. -/
lemma map_mem_skeletonLT_succ {n : ℕ} (j : cell C n) {y : Fin n → ℝ} (hy : ‖y‖ ≤ 1) :
    map n j y ∈ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) := by
  rw [Nat.cast_succ]
  exact closedCell_subset_skeletonLT n j ⟨y, mem_closedBall_zero_iff.2 hy, rfl⟩

/-- A point lies in `skeletonLT C (n + 1)` exactly when it lies in `skeletonLT C n` or is the image
of a point of the open unit ball under the characteristic map of an `n`-cell. -/
lemma mem_skeletonLT_succ_iff {n : ℕ} {x : X} :
    x ∈ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) ↔ x ∈ (skeletonLT C (n : ℕ∞) : Set X) ∨
      ∃ (j : cell C n) (y : Fin n → ℝ), ‖y‖ < 1 ∧ map n j y = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rw [Nat.cast_succ, ← skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ] at hx
    obtain hx | hx := hx
    · exact .inl hx
    obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.1 hx
    rcases (mem_closedBall_zero_iff.1 hy).lt_or_eq with hy | hy
    · exact .inr ⟨j, y, hy, rfl⟩
    · exact .inl (map_mem_skeletonLT_of_norm_eq_one j hy)
  · rintro (hx | ⟨j, y, hy, rfl⟩)
    · exact skeletonLT_mono (by exact_mod_cast n.le_succ) hx
    · exact map_mem_skeletonLT_succ j hy.le

/-- A map out of a relative CW complex sends `skeletonLT C (n + 1)` into a set `T` exactly when
it sends `skeletonLT C n` into `T` and sends every closed `n`-cell, read through its
characteristic map, into `T`. -/
lemma mapsTo_skeletonLT_succ_iff {Y : Type*} {n : ℕ} {g : C → Y} {T : Set Y} :
    MapsTo g {x : C | (x : X) ∈ skeletonLT C ((n + 1 : ℕ) : ℕ∞)} T ↔
      MapsTo g {x : C | (x : X) ∈ skeletonLT C n} T ∧ ∀ (j : cell C n) y, g (cellMap j y) ∈ T := by
  refine ⟨fun h ↦ ⟨h.mono_left fun x hx ↦ skeletonLT_mono (by exact_mod_cast n.le_succ) hx,
    fun j y ↦ h (map_mem_skeletonLT_succ j (mem_closedBall_zero_iff.1 y.property))⟩,
    fun ⟨h, hcell⟩ x hx ↦ ?_⟩
  obtain hx' | ⟨j, y, hy, hxy⟩ := (mem_skeletonLT_succ_iff (x := (x : X))).1 hx
  · exact h hx'
  · convert hcell j ⟨y, mem_closedBall_zero_iff.2 hy.le⟩
    exact Subtype.ext hxy.symm

/-- Every point of a relative CW complex lies in some skeleton above any given level. -/
lemma exists_mem_skeletonLT_add (k : ℕ) {x : X} (hx : x ∈ C) :
    ∃ j : ℕ, x ∈ (skeletonLT C ((k + j : ℕ) : ℕ∞) : Set X) := by
  rw [← iUnion_skeletonLT_eq_complex (C := C), mem_iUnion] at hx
  obtain ⟨j, hj⟩ := hx
  exact ⟨j, skeletonLT_mono (by exact_mod_cast Nat.le_add_left j k) hj⟩

variable {E : Type*}

end TauCeti
