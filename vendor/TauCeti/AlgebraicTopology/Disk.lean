/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Disk.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Category.TopCat.Sphere
public import Mathlib.Topology.Category.TopPair
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.Category.TopPair
public import TauCeti.Topology.Homotopy.Cube.Radius
public import TauCeti.Topology.Homotopy.Extension.Ball

import TauCeti.AlgebraicTopology.Sphere.Puncture
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Convex.Contractible
import TauCeti.Topology.Homotopy.Contractible

/-!
# Euclidean disks and their boundaries

The closed Euclidean disk is contractible, explicitly by the straight-line contraction
`TauCeti.diskContraction` onto its centre `TauCeti.diskCenter`, and its boundary is
path-connected when the disk has
dimension at least two, so `TopCat.sphere (n + 1)` is path-connected
(`TauCeti.TopCat.pathConnectedSpace_sphere`).  The disk is a `T₃` space, in particular Hausdorff,
so the inclusion of its boundary sphere is a closed embedding
(`TauCeti.TopCat.isClosedEmbedding_diskBoundaryInclusion`), and every sphere `TopCat.sphere n` is
Hausdorff and compact (`TauCeti.TopCat.t2Space_sphere`, `TauCeti.TopCat.compactSpace_sphere`).
This module also constructs the standard `TopPair` consisting of a disk and its boundary, providing
the topological input for relative-homology calculations. A map out of the boundary sphere is
null-homotopic exactly when it extends over the disk
(`TopCat.Hom.nullhomotopic_iff_exists_diskBoundaryInclusion_comp_eq`), which is how maps are
extended over attached cells.

Mathlib's `TopCat.diskBoundary n` is the universe lift of the unit sphere of
`EuclideanSpace ℝ (Fin n)`.  It is homeomorphic to the unit sphere of the Euclidean space
`EuclideanSpace ℝ (ULift (Fin n))` of the same dimension in the lifted universe
(`TauCeti.diskBoundaryHomeomorph`), and more generally the unit sphere of any real normed space of
dimension `n + 1` is homeomorphic to `TopCat.sphere n` (`TauCeti.sphereHomeomorphTopCatSphere`,
transporting homotopy equivalences via `ContinuousMap.HomotopyEquiv.topCatSphere`), which lets
results about unit spheres of inner product spaces in that universe be applied to it.  In
particular the boundary of the `n`-disk is empty exactly
when `n = 0` (`TauCeti.nonempty_diskBoundary_iff`), removing a single point leaves a contractible
subspace (`TauCeti.contractibleSpace_diskBoundary_compl_singleton`), and a point of the boundary
`S⁰` of the `1`-disk, like a point of the `1`-disk itself, is determined by its coordinate
(`TauCeti.diskBoundary_one_ext`, `TauCeti.disk_one_ext`), so `S⁰`
(`TopCat.sphere 0`) is a finite discrete two-point space (`TauCeti.TopCat.finite_sphere_zero`,
`TauCeti.TopCat.discreteTopology_sphere_zero`, `TauCeti.TopCat.natCard_diskBoundary_one`)
consisting of the poles `e₀` and `-e₀`
(`TauCeti.spherePlus`, `TauCeti.sphereMinus`, `TauCeti.eq_sphereMinus_or_eq_spherePlus` on
`TopCat.diskBoundary 1`, and `TauCeti.sphereZeroPlus`, `TauCeti.sphereZeroMinus`,
`TauCeti.eq_sphereZeroMinus_or_eq_sphereZeroPlus` typed on `TopCat.sphere 0`), joined in the
`1`-disk by the straight path `TauCeti.diskSegment`. The coordinate identifies the `1`-disk with
the interval `[-1, 1]` (`TauCeti.diskOneHomeomorphIcc`), carrying `S⁰` onto the endpoints `±1`
(`TauCeti.abs_diskOneHomeomorphIcc_eq_one_iff`). The antipodal map of the boundary sphere is
`TauCeti.diskBoundaryNeg`.  More generally, a linear isometry `e` of
`EuclideanSpace ℝ (Fin n)` induces homeomorphisms of the disk and of its boundary sphere,
compatible with the boundary
inclusion (`LinearIsometryEquiv.diskIso`, `LinearIsometryEquiv.diskBoundaryIso`); these are the
orthogonal reparametrizations of attached cells. Likewise a linear isometry of a normed space onto
`EuclideanSpace ℝ (Fin n)` identifies its closed unit ball with the disk
(`LinearIsometryEquiv.closedBallHomeomorphDisk`), which relabels the coordinates of balls in
`EuclideanSpace ℝ ι` for a finite index type `ι` of cardinality `n`.

The disk is also homeomorphic to the closed unit ball of the sup norm on `Fin n → ℝ`, with its
boundary going to the unit sphere (`TauCeti.diskHomeomorphClosedBall`), and its interior
`TauCeti.diskInterior` to the open unit ball; this is how the disk is
compared with the domains of characteristic maps of CW complexes and with the cube. In dimension one
it is the identity on coordinates (`TauCeti.coe_diskHomeomorphClosedBall_one_apply`). Composing it
with the affine homeomorphism `TauCeti.cubeHomeomorphClosedBall` of the cube onto the same ball
identifies the disk pair with the pair `TauCeti.cubeBoundaryPair n = (Iⁿ, ∂Iⁿ)` formed by the cube
and its boundary (`TauCeti.diskBoundaryPairIsoCube`). A singular cube of a pair sending the boundary
of the cube into the subspace is a map of pairs out of the cube pair
(`TauCeti.cubeBoundaryPairHom`). The product `Y × (Iᵐ, ∂Iᵐ)` of a space with the cube pair is the
pair of `Y × Iᵐ` over the preimage of the boundary of the cube
(`TauCeti.cubeBoundaryPairProdLeftIso`).
-/

public section

noncomputable section
open CategoryTheory
universe u

namespace TauCeti.TopCat

/-- The `n`-dimensional Euclidean disk is contractible. -/
instance contractibleSpace_disk (n : ℕ) :
    ContractibleSpace (TopCat.disk n) := by
  -- `TopCat.disk` stores its metric closed ball inside a `ULift`; the lift of the contractible
  -- closed ball is contractible by `ULift.contractibleSpace`.
  exact inferInstanceAs
    (ContractibleSpace (ULift (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)))

/-- The `n`-dimensional disk is a `T₃` space, in particular Hausdorff, being homeomorphic to a
closed ball in Euclidean space. -/
instance t3Space_disk (n : ℕ) : T3Space (TopCat.disk.{u} n) :=
  -- The `TopCat` carrier of `TopCat.disk n` is, by definition, the lift of the metric closed
  -- ball; instance synthesis does not unfold the `TopCat.disk` wrapper on its own.
  inferInstanceAs (T3Space (ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)))

/-- The `n`-dimensional disk is compact, being homeomorphic to a closed ball in Euclidean space. -/
instance compactSpace_disk (n : ℕ) : CompactSpace (TopCat.disk.{u} n) :=
  -- As for `TauCeti.TopCat.t3Space_disk`, the carrier is the lift of the metric closed ball.
  inferInstanceAs (CompactSpace (ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)))

/-- The inclusion `∂𝔻 n ⟶ 𝔻 n` of the boundary sphere of the disk is a closed embedding, being an
injective map from a compact space to a Hausdorff one. -/
theorem isClosedEmbedding_diskBoundaryInclusion (n : ℕ) :
    Topology.IsClosedEmbedding (TopCat.diskBoundaryInclusion.{u} n) :=
  (TopCat.diskBoundaryInclusion n).hom.continuous.isClosedEmbedding
    ((TopCat.mono_iff_injective _).1 inferInstance)

/-- The inclusion `∂𝔻 n ⟶ 𝔻 n` of the boundary sphere of the disk keeps the underlying vector of
`EuclideanSpace ℝ (Fin n)`. -/
lemma coe_diskBoundaryInclusion_apply_down (n : ℕ) (s : TopCat.diskBoundary.{u} n) :
    ((TopCat.diskBoundaryInclusion n s :
      ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) =
      ((s : ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) :=
  rfl

end TauCeti.TopCat

namespace TopCat.Hom

end TopCat.Hom

namespace TauCeti

/-- The standard pair consisting of the `n`-dimensional disk and its boundary, used to express
relative singular homology of the disk with respect to its boundary. -/
abbrev diskBoundaryPair (n : ℕ) : TopPair.{u} :=
  TopPair.of (TopCat.diskBoundaryInclusion n)
    (TopCat.isClosedEmbedding_diskBoundaryInclusion n).isEmbedding

/-- The underlying map of `diskBoundaryPair n` is the standard boundary inclusion. -/
-- This equation is definitional for the reducible abbreviation; an `@[simp]` attribute would be
-- rejected by `simpNF` as a duplicate rule.
lemma diskBoundaryPair_map (n : ℕ) :
    (diskBoundaryPair n).map = TopCat.diskBoundaryInclusion n := (rfl)

/-- The ambient space of the pair consisting of a disk and its boundary is contractible.  This
lets instances about pairs with contractible ambient space apply to `diskBoundaryPair n`. -/
instance contractibleSpace_diskBoundaryPair_fst (n : ℕ) :
    ContractibleSpace (diskBoundaryPair.{u} n).fst :=
  TopCat.contractibleSpace_disk n

/-- Mathlib's boundary `TopCat.diskBoundary n` of the `n`-disk, the universe lift of the unit
sphere of `EuclideanSpace ℝ (Fin n)`, is homeomorphic to the unit sphere of the Euclidean space
`EuclideanSpace ℝ (ULift (Fin n))` of the same dimension in the lifted universe. -/
def diskBoundaryHomeomorph (n : ℕ) :
    TopCat.diskBoundary.{u} n ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (ULift.{u} (Fin n))) 1 :=
  Homeomorph.ulift.trans <|
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.ulift.{u}.symm : Fin n ≃ ULift.{u} (Fin n)))
      |>.toHomeomorph.subtype fun x ↦ by simp

/-- The point of the unit sphere of `EuclideanSpace ℝ (ULift (Fin n))` corresponding to a point of
the boundary sphere under `TauCeti.diskBoundaryHomeomorph` has the same coordinates, reindexed. -/
lemma coe_diskBoundaryHomeomorph_apply {n : ℕ} (x : TopCat.diskBoundary.{u} n) :
    (diskBoundaryHomeomorph n x : EuclideanSpace ℝ (ULift.{u} (Fin n))) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.ulift.{u}.symm : Fin n ≃ ULift.{u} (Fin n))
        x.down :=
  (rfl)

/-- The coordinates of the point of the boundary sphere corresponding to a point of the unit sphere
of `EuclideanSpace ℝ (ULift (Fin n))` under `TauCeti.diskBoundaryHomeomorph`. -/
lemma diskBoundaryHomeomorph_symm_apply_down_apply {n : ℕ}
    (v : Metric.sphere (0 : EuclideanSpace ℝ (ULift.{u} (Fin n))) 1) (i : Fin n) :
    ((((diskBoundaryHomeomorph n).symm v : TopCat.diskBoundary.{u} n) :
      ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) i = (v : EuclideanSpace ℝ (ULift.{u} (Fin n))) (ULift.up i) := by
  rw [diskBoundaryHomeomorph]
  rfl

/-- The homeomorphism from the Euclidean closed unit disk `TopCat.disk n` onto the closed unit ball
of the sup norm on `Fin n → ℝ`: the radial rescaling `ContinuousLinearEquiv.unitBallHomeomorph` of
the coordinate identification `EuclideanSpace.equiv` (`TauCeti.coe_diskHomeomorphClosedBall_apply`).
It carries the boundary sphere onto the unit sphere of the sup norm
(`TauCeti.norm_diskHomeomorphClosedBall_eq_one_iff`). -/
def diskHomeomorphClosedBall (n : ℕ) : TopCat.disk.{u} n ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 :=
  Homeomorph.ulift.trans <| ((EuclideanSpace.equiv (Fin n) ℝ).unitBallHomeomorph.image _).trans
    (Homeomorph.setCongr (EuclideanSpace.equiv (Fin n) ℝ).image_unitBallHomeomorph_closedBall)

@[simp]
lemma coe_diskHomeomorphClosedBall_apply {n : ℕ} (z : TopCat.disk.{u} n) :
    (diskHomeomorphClosedBall n z : Fin n → ℝ) =
      (EuclideanSpace.equiv (Fin n) ℝ).unitBallHomeomorph
        ((z : ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
          EuclideanSpace ℝ (Fin n)) :=
  (rfl)

/-- A point of the Euclidean disk `TopCat.disk n` lies on its boundary sphere exactly when it has
norm one. -/
lemma mem_range_diskBoundaryInclusion_iff {n : ℕ} (z : TopCat.disk.{u} n) :
    z ∈ Set.range (TopCat.diskBoundaryInclusion.{u} n) ↔
      ‖((z : ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n))‖ = 1 := by
  refine ⟨?_, fun h ↦ ⟨ULift.up ⟨_, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩⟩
  rintro ⟨s, rfl⟩
  -- The boundary inclusion keeps the underlying point of the sphere.
  exact mem_sphere_zero_iff_norm.1
    (s : ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).down.property

/-- The centre `0` of the Euclidean disk `TopCat.disk n`. -/
def diskCenter (n : ℕ) : TopCat.disk.{u} n :=
  (ULift.up ⟨0, Metric.mem_closedBall_self zero_le_one⟩ :
    ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))

@[simp]
lemma coe_diskCenter_down (n : ℕ) :
    (((diskCenter.{u} n : TopCat.disk.{u} n) :
      ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) = 0 :=
  (rfl)

/-- The centre of the disk does not lie on its boundary sphere. -/
lemma diskCenter_notMem_range_diskBoundaryInclusion (n : ℕ) :
    diskCenter.{u} n ∉ Set.range (TopCat.diskBoundaryInclusion.{u} n) := by
  rw [mem_range_diskBoundaryInclusion_iff, coe_diskCenter_down]
  simp

/-- A point of the disk is sent to the unit sphere of the sup norm by
`TauCeti.diskHomeomorphClosedBall` exactly when it lies on the boundary sphere. -/
lemma norm_diskHomeomorphClosedBall_eq_one_iff {n : ℕ} (z : TopCat.disk.{u} n) :
    ‖(diskHomeomorphClosedBall n z : Fin n → ℝ)‖ = 1 ↔
      z ∈ Set.range (TopCat.diskBoundaryInclusion.{u} n) := by
  rw [coe_diskHomeomorphClosedBall_apply, ← mem_sphere_zero_iff_norm,
    mem_range_diskBoundaryInclusion_iff, ← mem_sphere_zero_iff_norm]
  conv_lhs => rw [← (EuclideanSpace.equiv (Fin n) ℝ).image_unitBallHomeomorph_sphere]
  exact (EuclideanSpace.equiv (Fin n) ℝ).unitBallHomeomorph.injective.mem_set_image

/-- The radial comparison sends exactly the points outside the boundary sphere to the open
max-norm unit ball. -/
lemma diskHomeomorphClosedBall_mem_ball_iff {n : ℕ} (z : TopCat.disk.{u} n) :
    (diskHomeomorphClosedBall n z : Fin n → ℝ) ∈ Metric.ball 0 1 ↔
      z ∈ (Set.range (TopCat.diskBoundaryInclusion n))ᶜ := by
  rw [mem_ball_zero_iff, Set.mem_compl_iff,
    ← norm_diskHomeomorphClosedBall_eq_one_iff]
  exact (lt_iff_le_and_ne).trans
    (and_iff_right (mem_closedBall_zero_iff.1 (diskHomeomorphClosedBall n z).property))

/-- The dimension of the Euclidean space `EuclideanSpace ℝ (ULift (Fin n))`. -/
lemma finrank_euclideanSpace_ulift_fin (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (ULift.{u} (Fin n))) = n := by
  rw [finrank_euclideanSpace, Fintype.card_ulift, Fintype.card_fin]

/-- A disk boundary is Hausdorff, as a lifted subspace of Euclidean space. -/
instance t2Space_diskBoundary (n : ℕ) : T2Space (TopCat.diskBoundary.{u} n) :=
  -- Expose the carrier once here, so consumers need not unfold the `TopCat` wrapper.
  inferInstanceAs (T2Space (ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)))

/-- A disk boundary is compact, as a lifted sphere in Euclidean space. -/
instance compactSpace_diskBoundary (n : ℕ) : CompactSpace (TopCat.diskBoundary.{u} n) :=
  -- Expose the carrier once here, so consumers need not unfold the `TopCat` wrapper.
  inferInstanceAs (CompactSpace (ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)))

/-- The `n`-sphere is Hausdorff, being the boundary of the `(n + 1)`-disk. -/
instance t2Space_sphere (n : ℕ) : T2Space (TopCat.sphere.{u} n) :=
  inferInstanceAs (T2Space (TopCat.diskBoundary.{u} (n + 1)))

/-- **A punctured boundary sphere is contractible**: removing a single point from
`TopCat.diskBoundary n` leaves a contractible subspace, in every universe and every dimension. -/
theorem contractibleSpace_diskBoundary_compl_singleton {n : ℕ}
    (s : TopCat.diskBoundary.{u} n) :
    ContractibleSpace ({s}ᶜ : Set (TopCat.diskBoundary.{u} n)) :=
  let e : (TopCat.diskBoundary.{u} n : Type u) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := Homeomorph.ulift
  (e.subtype (q := (· ∈ ({e s}ᶜ : Set _))) fun _ ↦
    e.injective.ne_iff.symm).contractibleSpace_iff.mpr
    (contractibleSpace_sphere_compl_singleton (e s))

/-- The boundary of the `0`-disk is empty. -/
instance isEmpty_diskBoundary_zero : IsEmpty (TopCat.diskBoundary.{u} 0) :=
  have : Subsingleton (EuclideanSpace ℝ (ULift.{u} (Fin 0))) :=
    Module.finrank_zero_iff.mp (finrank_euclideanSpace_ulift_fin 0)
  have : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (ULift.{u} (Fin 0))) 1) :=
    Set.isEmpty_coe_sort.mpr (Metric.sphere_eq_empty_of_subsingleton one_ne_zero)
  (diskBoundaryHomeomorph 0).toEquiv.isEmpty

/-- The boundary sphere of a disk of positive dimension is nonempty. -/
instance nonempty_diskBoundary_succ (n : ℕ) : Nonempty (TopCat.diskBoundary.{u} (n + 1)) :=
  ⟨ULift.up ⟨EuclideanSpace.single 0 1, by simp⟩⟩

/-- The boundary sphere of the `n`-disk is nonempty exactly when `n ≠ 0`. -/
@[simp]
theorem nonempty_diskBoundary_iff {n : ℕ} : Nonempty (TopCat.diskBoundary.{u} n) ↔ n ≠ 0 := by
  cases n
  · simpa using not_nonempty_iff.2 isEmpty_diskBoundary_zero
  · simpa using nonempty_diskBoundary_succ _

/-- The standard orthonormal basis of `EuclideanSpace ℝ (ULift (Fin 1))`. -/
abbrev sphereZeroBasis : OrthonormalBasis (Fin 1) ℝ (EuclideanSpace ℝ (ULift.{u} (Fin 1))) :=
  (EuclideanSpace.basisFun (ULift.{u} (Fin 1)) ℝ).reindex Equiv.ulift

/-- The positive pole `e₀` (`1`) of `TopCat.sphere 0` (`= TopCat.diskBoundary 1`). -/
def spherePlus : TopCat.diskBoundary.{u} 1 :=
  (diskBoundaryHomeomorph 1).symm ⟨sphereZeroBasis 0, by simp⟩

/-- The negative pole `-e₀` (`-1`) of `TopCat.sphere 0` (`= TopCat.diskBoundary 1`). -/
def sphereMinus : TopCat.diskBoundary.{u} 1 :=
  (diskBoundaryHomeomorph 1).symm (-⟨sphereZeroBasis 0, by simp⟩)

/-- `TauCeti.spherePlus` is the image of `sphereZeroBasis 0` under `(diskBoundaryHomeomorph 1)⁻¹`.
-/
lemma spherePlus_def :
    spherePlus.{u} = (diskBoundaryHomeomorph 1).symm ⟨sphereZeroBasis 0, by simp⟩ := (rfl)

/-- `TauCeti.sphereMinus` is the image of `-sphereZeroBasis 0` under `(diskBoundaryHomeomorph 1)⁻¹`.
-/
lemma sphereMinus_def :
    sphereMinus.{u} = (diskBoundaryHomeomorph 1).symm (-⟨sphereZeroBasis 0, by simp⟩) := (rfl)

/-- The coordinate of `TauCeti.spherePlus` in `EuclideanSpace ℝ (Fin 1)` is `1`. -/
@[simp]
lemma spherePlus_down_apply_zero :
    (((spherePlus.{u} : TopCat.diskBoundary.{u} 1) :
      ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)).down :
        EuclideanSpace ℝ (Fin 1)) 0 = 1 := by
  simp [spherePlus, diskBoundaryHomeomorph_symm_apply_down_apply]

/-- The coordinate of `TauCeti.sphereMinus` in `EuclideanSpace ℝ (Fin 1)` is `-1`. -/
@[simp]
lemma sphereMinus_down_apply_zero :
    (((sphereMinus.{u} : TopCat.diskBoundary.{u} 1) :
      ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)).down :
        EuclideanSpace ℝ (Fin 1)) 0 = -1 := by
  simp [sphereMinus, diskBoundaryHomeomorph_symm_apply_down_apply]

/-- Under `TopCat.diskBoundaryInclusion 1`, `TauCeti.spherePlus` has coordinate `1`. -/
@[simp]
lemma spherePlus_coord :
    (((TopCat.diskBoundaryInclusion.{u} 1 spherePlus) :
      ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)).down :
        EuclideanSpace ℝ (Fin 1)) 0 = 1 := by
  rw [TauCeti.TopCat.coe_diskBoundaryInclusion_apply_down, spherePlus_down_apply_zero]

/-- Under `TopCat.diskBoundaryInclusion 1`, `TauCeti.sphereMinus` has coordinate `-1`. -/
@[simp]
lemma sphereMinus_coord :
    (((TopCat.diskBoundaryInclusion.{u} 1 sphereMinus) :
      ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)).down :
        EuclideanSpace ℝ (Fin 1)) 0 = -1 := by
  rw [TauCeti.TopCat.coe_diskBoundaryInclusion_apply_down, sphereMinus_down_apply_zero]

/-- The subspace of the pair consisting of the `0`-disk and its boundary is empty.  This lets
instances about pairs with empty subspace apply to `diskBoundaryPair 0`. -/
instance isEmpty_diskBoundaryPair_zero_snd : IsEmpty (diskBoundaryPair.{u} 0).snd :=
  inferInstanceAs (IsEmpty (TopCat.diskBoundary.{u} 0))

section CubePair

open scoped unitInterval Topology

variable (n : ℕ)

/-- The cube `Iⁿ` and its boundary `∂Iⁿ` as a topological pair, lifted to the universe `w`. -/
abbrev cubeBoundaryPair : TopPair.{u} :=
  TopPair.ofSubset (X := TopCat.of (ULift.{u} (I^(Fin n))))
    (ULift.down ⁻¹' Cube.boundary (Fin n))

/-- The homeomorphism from the Euclidean disk `Dⁿ` onto the cube `Iⁿ`: the radial rescaling of the
disk onto the closed unit ball of the sup norm on `Fin n → ℝ`, followed by the inverse of the affine
homeomorphism `TauCeti.cubeHomeomorphClosedBall` of the cube onto that ball. -/
def diskHomeomorphCube : TopCat.disk.{u} n ≃ₜ (I^(Fin n)) :=
  (diskHomeomorphClosedBall n).trans (cubeHomeomorphClosedBall (Fin n)).symm

variable {n} in
/-- `TauCeti.diskHomeomorphCube` is the radial rescaling of the disk onto the closed unit ball of
the sup norm, followed by the inverse of the affine homeomorphism of the cube onto that ball. -/
lemma diskHomeomorphCube_apply (z : TopCat.disk.{u} n) :
    diskHomeomorphCube n z =
      (cubeHomeomorphClosedBall (Fin n)).symm (diskHomeomorphClosedBall n z) := by
  rw [diskHomeomorphCube, Homeomorph.trans_apply]

variable {n} in
/-- `TauCeti.diskHomeomorphCube` carries the boundary sphere of the disk onto the boundary of the
cube. -/
theorem diskHomeomorphCube_mem_boundary_iff (z : TopCat.disk.{u} n) :
    diskHomeomorphCube n z ∈ Cube.boundary (Fin n) ↔
      z ∈ Set.range (TopCat.diskBoundaryInclusion.{u} n) := by
  rw [← norm_diskHomeomorphClosedBall_eq_one_iff, ← norm_cubeHomeomorphClosedBall_eq_one_iff,
    diskHomeomorphCube, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]

variable {n} in
/-- The point of the closed ball corresponding to a point of the cube has norm one exactly when the
point lies on the boundary of the cube. -/
theorem norm_down_diskHomeomorphCube_symm_eq_one_iff (y : I^(Fin n)) :
    ‖(((diskHomeomorphCube.{u} n).symm y :
        ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
          EuclideanSpace ℝ (Fin n))‖ = 1 ↔ y ∈ Cube.boundary (Fin n) := by
  rw [← mem_range_diskBoundaryInclusion_iff, ← diskHomeomorphCube_mem_boundary_iff,
    Homeomorph.apply_symm_apply]

/-- The homeomorphism `TauCeti.diskHomeomorphCube` as an isomorphism in `TopCat` from the disk
onto the lifted cube. -/
private def diskIsoCube : TopCat.disk.{u} n ≅ TopCat.of (ULift.{u} (I^(Fin n))) :=
  TopCat.isoOfHomeo ((diskHomeomorphCube n).trans Homeomorph.ulift.{u}.symm)

/-- The homeomorphism `TauCeti.diskHomeomorphCube` as a map of pairs `(Dⁿ, Sⁿ⁻¹) ⟶ (Iⁿ, ∂Iⁿ)`. -/
def diskBoundaryPairToCube : diskBoundaryPair.{u} n ⟶ cubeBoundaryPair.{u} n :=
  TopPair.ofHom (diskIsoCube n).hom
    (TopCat.ofHom ⟨fun s ↦ ⟨ULift.up (diskHomeomorphCube n (TopCat.diskBoundaryInclusion n s)),
      (diskHomeomorphCube_mem_boundary_iff _).2 ⟨s, rfl⟩⟩,
      (continuous_uliftUp.comp ((diskHomeomorphCube n).continuous.comp
        (TopCat.diskBoundaryInclusion n).hom.continuous)).subtype_mk _⟩)
    (by ext; rfl)

variable {n} in
/-- On the disk, `TauCeti.diskBoundaryPairToCube` is `TauCeti.diskHomeomorphCube`. -/
lemma diskBoundaryPairToCube_fst_apply_down (z : (diskBoundaryPair.{u} n).fst) :
    (TopPair.Hom.fst (diskBoundaryPairToCube.{u} n) z).down = diskHomeomorphCube n z :=
  (rfl)

variable {n} in
/-- On the boundary sphere, `TauCeti.diskBoundaryPairToCube` is `TauCeti.diskHomeomorphCube`. -/
lemma diskBoundaryPairToCube_snd_apply_down (s : (diskBoundaryPair.{u} n).snd) :
    (TopPair.Hom.snd (diskBoundaryPairToCube.{u} n) s).val.down =
      diskHomeomorphCube n (TopCat.diskBoundaryInclusion n s) := by
  rw [diskBoundaryPairToCube]
  rfl

private lemma surjective_snd_diskBoundaryPairToCube :
    Function.Surjective (TopPair.Hom.snd (diskBoundaryPairToCube.{u} n)) := by
  rintro ⟨y, hy⟩
  obtain ⟨s, hs⟩ := (diskHomeomorphCube_mem_boundary_iff ((diskHomeomorphCube n).symm y.down)).1
    (by rwa [Homeomorph.apply_symm_apply])
  refine ⟨s, Subtype.ext (ULift.ext ?_)⟩
  -- The subspace component of the map is `TauCeti.diskHomeomorphCube` on the boundary sphere.
  change diskHomeomorphCube n (TopCat.diskBoundaryInclusion n s) = y.down
  rw [hs, Homeomorph.apply_symm_apply]

/-- **The disk pair is the cube pair**: `TauCeti.diskBoundaryPairToCube` is an isomorphism of
pairs `(Dⁿ, Sⁿ⁻¹) ≅ (Iⁿ, ∂Iⁿ)`. -/
def diskBoundaryPairIsoCube : diskBoundaryPair.{u} n ≅ cubeBoundaryPair.{u} n :=
  have : IsIso (TopPair.Hom.fst (diskBoundaryPairToCube.{u} n)) :=
    inferInstanceAs (IsIso (diskIsoCube n).hom)
  have := TopPair.isIso_of_isIso_fst_of_surjective_snd _ (surjective_snd_diskBoundaryPairToCube n)
  asIso (diskBoundaryPairToCube n)

@[simp]
lemma diskBoundaryPairIsoCube_hom : (diskBoundaryPairIsoCube.{u} n).hom =
    diskBoundaryPairToCube n :=
  (rfl)

/-- In dimension one the radial rescaling `TauCeti.diskHomeomorphClosedBall` is the identity on
coordinates, since the Euclidean and the sup norms on `ℝ¹` agree. -/
lemma coe_diskHomeomorphClosedBall_one_apply (z : TopCat.disk.{u} 1) :
    (diskHomeomorphClosedBall 1 z : Fin 1 → ℝ) =
      fun _ ↦ ((z : ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)).down :
        EuclideanSpace ℝ (Fin 1)) 0 := by
  have hc (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace.equiv (Fin 1) ℝ x = fun _ ↦ x 0 :=
    funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
  rw [coe_diskHomeomorphClosedBall_apply,
    ContinuousLinearEquiv.unitBallHomeomorph_apply_of_norm_map _ (fun x ↦ by
      rw [hc, pi_norm_const, EuclideanSpace.norm_fin_one, Real.norm_eq_abs]), hc]

/-- The homeomorphism of the `1`-disk onto the interval sends the boundary point with positive
coordinate to `1`. -/
lemma diskHomeomorphCube_one_of_pos (z : TopCat.disk.{u} 1)
    (hz : z ∈ Set.range (TopCat.diskBoundaryInclusion.{u} 1))
    (hpos : 0 < ((z : ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)).down :
      EuclideanSpace ℝ (Fin 1)) 0) :
    diskHomeomorphCube 1 z = fun _ ↦ 1 := by
  have habs := (mem_range_diskBoundaryInclusion_iff z).1 hz
  rw [EuclideanSpace.norm_fin_one, abs_of_pos hpos] at habs
  have h1 : (diskHomeomorphClosedBall 1 z : Fin 1 → ℝ) 0 = 1 :=
    (congrFun (coe_diskHomeomorphClosedBall_one_apply z) 0).trans habs
  funext i
  rw [Subsingleton.elim i 0]
  ext
  rw [diskHomeomorphCube_apply, coe_cubeHomeomorphClosedBall_symm_apply, h1]
  norm_num

/-- The homeomorphism of the `1`-disk onto the interval sends the boundary point with negative
coordinate to `0`. -/
lemma diskHomeomorphCube_one_of_neg (z : TopCat.disk.{u} 1)
    (hz : z ∈ Set.range (TopCat.diskBoundaryInclusion.{u} 1))
    (hneg : ((z : ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)).down :
      EuclideanSpace ℝ (Fin 1)) 0 < 0) :
    diskHomeomorphCube 1 z = fun _ ↦ 0 := by
  have habs := (mem_range_diskBoundaryInclusion_iff z).1 hz
  rw [EuclideanSpace.norm_fin_one, abs_of_neg hneg] at habs
  have h1 : (diskHomeomorphClosedBall 1 z : Fin 1 → ℝ) 0 = -1 :=
    (congrFun (coe_diskHomeomorphClosedBall_one_apply z) 0).trans (neg_eq_iff_eq_neg.1 habs)
  funext i
  rw [Subsingleton.elim i 0]
  ext
  rw [diskHomeomorphCube_apply, coe_cubeHomeomorphClosedBall_symm_apply, h1]
  norm_num

/-- The cube `Iⁿ` is contractible, being homeomorphic to the disk. -/
instance contractibleSpace_cubeBoundaryPair_fst (n : ℕ) :
    ContractibleSpace (cubeBoundaryPair.{u} n).fst :=
  ((diskHomeomorphCube.{u} n).trans Homeomorph.ulift.symm).symm.contractibleSpace

end CubePair

end TauCeti

namespace LinearIsometryEquiv

section ClosedBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))

end ClosedBall

variable {n : ℕ} (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))

end LinearIsometryEquiv

namespace TauCeti

/-- The unit sphere of any real normed space `F` of dimension `n + 1` is homeomorphic to
`TopCat.sphere.{u} n` in any target universe `u`. -/
def sphereHomeomorphTopCatSphere {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (hF : Module.finrank ℝ F = n + 1) :
    Metric.sphere (0 : F) 1 ≃ₜ TopCat.sphere.{u} n :=
  haveI : FiniteDimensional ℝ F := Module.finite_of_finrank_eq_succ hF
  (sphereHomeomorphOfFinrankEq
      (hF.trans (finrank_euclideanSpace_ulift_fin.{u} (n + 1)).symm)).trans
    (diskBoundaryHomeomorph (n + 1)).symm

end TauCeti

namespace ContinuousMap.HomotopyEquiv

open scoped ContinuousMap

variable {X : Type u} [TopologicalSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

end ContinuousMap.HomotopyEquiv

end
