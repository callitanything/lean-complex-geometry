/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
-- Modified copy of TauCeti/Topology/Homotopy/Path.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Subpath
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import TauCeti.Topology.UnitInterval
-- Private: `Path.Homotopic.map_trans_evalAt` is used only in the proofs of
-- `exists_trans_homotopic_trans_of_homotopicWith` and `map_nullhomotopic_of_nullhomotopic` below,
-- so this import is not re-exported.
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Path homotopy helpers

Small path and path-homotopy lemmas, mostly for the universal-cover construction. The
quotient subpath identities are adapted from Kim Morrison's Mathlib universal-cover drafts,
especially [#31576](https://github.com/leanprover-community/mathlib4/pull/31576) and
[#38292](https://github.com/leanprover-community/mathlib4/pull/38292), following the earlier
Tau Ceti work in [#42](https://github.com/TauCetiProject/TauCeti/pull/42).

`Path.exists_homotopy_forall_mem_of_isSimplyConnected` is not from that source: it records that
`SimplyConnectedSpace.paths_homotopic`, applied in a subspace `↥V`, yields a homotopy in the
ambient space whose intermediate paths all stay in `V`. Analytic continuation consumes it in
`Analysis/Complex/Conformal/GlobalBranch.lean`.

`Path.continuousFamily` packages a jointly continuous map on `Y × [0, 1]` with fixed ends as a
continuous family of paths, and `Path.ofContinuousFamily` reads the case `Y = [0, 1]` with
prescribed end paths as a path between paths. The smoothing of caps in
`Geometry/Symplectic/Floer/Cap/Smoothing.lean` feeds such families to
`Path.homotopic_of_continuous_square`, and `IsSmoothBasedCap.toPath` in
`Geometry/Symplectic/Floer/Cap/Area.lean` is built with `Path.ofContinuousFamily`.
`ContinuousMap.pathTrans` and `ContinuousMap.pathSymm` concatenate and reverse continuous families
of paths pointwise. A homotopy between constant maps is such a family
(`ContinuousMap.Homotopy.evalAtEquiv`), and this identification matches the concatenation and
reversal of homotopies with `pathTrans` and `pathSymm`; the paths traced by concatenated and
reversed homotopies are computed by `ContinuousMap.Homotopy.evalAt_trans` and `evalAt_symm`, and
those traced by reversed pullbacks with their ends rewritten by
`ContinuousMap.Homotopy.coe_map_evalAt_cast_symm_compContinuousMap` and
`coe_cast_evalAt_cast_symm_compContinuousMap`.
`Topology/Homotopy/Homotopic/Homotopy.lean` reads homotopy of homotopies between constant maps
through `evalAtEquiv`.

`Path.homotopic_of_continuous_square` is likewise adapted from Kim Morrison's
[#38292](https://github.com/leanprover-community/mathlib4/pull/38292). It is used by
`AlgebraicTopology/UniversalCover/BasedPath.lean`, where it previously lived privately, and by
`AlgebraicTopology/Sphere/Puncture.lean`. With `Path.continuousFamily` it shows that any two
paths between the same two paths in `[0, 1]` are homotopic, through the straight line between them
(`Path.homotopic_of_unitInterval`); paths of loops running along a path `p` are compared through
this case in `Topology/Homotopy/HomotopyGroup/Conjugation/LoopTrans.lean`. The moving-basepoint
variant of `Path.homotopic_of_continuous_square`
`Path.exists_trans_homotopic_trans_of_homotopicWith` reads a homotopy of loops through closed paths
as the square `γ₀ · δ ≃ δ · γ₁` along the track `δ` of the base point; it identifies free homotopy
classes of loops with conjugacy classes in
`AlgebraicTopology/FundamentalGroup/FreeLoop.lean`, together with the converse
`Path.homotopicWith_trans_trans_symm`: a conjugate loop `χ · ℓ · χ⁻¹` is homotopic to `ℓ` through
closed paths. Its family version `Path.homotopicWith_uncurry_trans_trans_symm` gives the conjugation
homotopy of families of loops in `Topology/MappingSpace/Sphere/LoopFamily.lean`. The family version
`Path.homotopic_trans_symm_trans_trans_symm` of the cancellation `ρ⁻¹ · ρ ≃ refl` shrinks a
detour `(α · ρ⁻¹) · (ρ · β⁻¹)` to `α · β⁻¹` uniformly in a parameter, as a homotopy of maps into the
space of paths; it compares families of loops on spheres with products of loops in
`AlgebraicTopology/Sphere/Stiefel/MeridianProduct.lean`. The lemma
`Path.Homotopic.refl_of_forall_mem_of_nullhomotopic` is not from #38292; it was factored out of
`AlgebraicTopology/SemilocallySimplyConnected/Basic.lean`,
`Path.Homotopic.refl_of_compact_nullhomotopic` specializes it to spaces in which every map from a
compact space is null-homotopic, and `TauCeti.simplyConnectedSpace_of_compact_nullhomotopic`
upgrades compact-source null-homotopy on a path-connected space to `SimplyConnectedSpace`.

`Path.exists_monotone_range_subpath_subset` subdivides a path, by the Lebesgue number lemma on the
unit interval, so that each consecutive subpath lies in a member of a given family of sets. It is
used for the generation half of the groupoid van Kampen theorem in
`AlgebraicTopology/FundamentalGroupoid/CoverGeneration.lean`, and, repackaged over a
`unitInterval.Partition` as `Path.exists_partition_with_property`, for the tube construction in
`Topology/Homotopy/TubeNeighborhood.lean`. That construction also uses
`unitInterval.exists_vertex_family`, the path-connected vertex neighbourhoods of such a
subdivision; `IsPathHomotopyTrivial`, the property of a set that paths in it with common endpoints
are homotopic in the ambient space; and the pasting lemma
`Path.Homotopic.trans_of_subpath_trans`, which assembles homotopies over the segments of a
partition into a homotopy of the whole paths.

`IsSimplyConnected.isPathHomotopyTrivial` records that a simply connected set is
path-homotopy-trivial. `AlgebraicTopology/ThricePuncturedSphere/LoopAtInfinity.lean` uses it to
compare paths inside a closed half-plane.

`Path.trans_apply_of_eq_two_mul` and `Path.trans_apply_of_eq_two_mul_sub_one` express a value of a
concatenation as a value of one of its two halves, and `Path.subpath_apply_mem` bounds the values
of a subpath by the values of the path on an interval containing its endpoints. `Path.coe_subpath`
and `Path.subpath_subpath_apply` evaluate a subpath and a subpath of a subpath, and
`Path.cast_subpath_eq_codRestrict` identifies a subpath of a path in a subset, cast to the
endpoints of a corestricted subpath, with that corestriction. The last two are used by the gluing
construction in `AlgebraicTopology/FundamentalGroupoid/Glue.lean`.
`Path.subpath_apply_of_apply` says that a subpath of a path that is pointwise the image of another
path under a map is pointwise the image of the corresponding subpath.

The path-homotopy quotient API also records that reversing twice is the identity, that the
reverse of the constant class is constant, left and right cancellation of concatenation
(`Path.Homotopic.Quotient.trans_left_cancel`, `Path.Homotopic.Quotient.trans_right_cancel`),
naturality of homotopy traces along path classes (`Path.Homotopic.Quotient.map_trans_evalAt`,
`Path.Homotopic.Quotient.evalAt_trans_map_of_mk_evalAt_eq`,
`Path.Homotopic.Quotient.homotopic_refl_evalAt_of_mk_evalAt_eq`), endpoint-cast rules
(`Path.Homotopic.Quotient.cast_refl_trans`, `Path.Homotopic.Quotient.trans_cast_refl`), and that
mapping a composite class and casting its endpoints composes the cast images of the factors
(`Path.Homotopic.Quotient.map_trans_cast`). `Path.refl_trans_eq_reparam`, the left counterpart of
Mathlib's `Path.Homotopy.trans_refl_reparam`, and `map_trans_cast` are used by the gluing of caps
along a pair of pants in `Geometry/Symplectic/Floer/Cap/Loop.lean`.
`Path.Homotopic.of_coe_eq` transfers a homotopy to paths with the same values whose end points are
written differently.
`Path.Homotopy.reflTransSymm_apply` evaluates Mathlib's homotopy from the constant path to
`p.trans p.symm`, which has no `simps` lemmas of its own.
`Path.symm_apply_continuous_family` and `Path.trans_apply_continuous_family` reverse and
concatenate continuous families of paths between paths whose ends move with the member, such as
paths of loops at moving base points. Such paths of paths do not lie in one fixed path space, so
Mathlib's `Path.symm_continuous_family` and `Path.trans_continuous_family` do not apply to them
directly; concatenation applies the latter to the paths in the underlying space traced at each
fixed loop time.

Every point of a path lies in the path component of its source (`Path.mem_pathComponent`). So the
paths in a subspace `S` starting at a point whose path component lies in `S` are the paths of the
ambient space: the inclusion of `S` induces a homeomorphism of path spaces
(`Path.subtypeValHomeomorph`). In particular a path component, with the subspace topology, has
the loop space of the ambient space at each of its points.
-/

public section

open scoped unitInterval
open Topology Set

namespace Path
variable {X : Type*} [TopologicalSpace X]

/-- Restrict a path whose image lies in a subset to a path in the corresponding subtype.
The source and target are the given subtype endpoints, and coercing the restricted path back to
`X` recovers the original path pointwise. -/
def codRestrict {s : Set X} {x y : s} (γ : Path x.val y.val) (hmem : ∀ t, γ t ∈ s) :
    Path x y where
  toFun := s.codRestrict γ hmem
  continuous_toFun := γ.continuous.codRestrict hmem
  source' := Subtype.ext γ.source
  target' := Subtype.ext γ.target

/-- The underlying point of `γ.codRestrict hmem` at time `t` is just `γ t`, viewed in `X`. -/
@[simp]
theorem codRestrict_coe {s : Set X} {x y : s} (γ : Path x.val y.val) (hmem : ∀ t, γ t ∈ s) (t : I) :
    (γ.codRestrict hmem t : X) = γ t := by
  rfl

/-- Mapping `γ.codRestrict hmem` back along the subtype inclusion recovers `γ`. -/
@[simp]
theorem map_codRestrict {s : Set X} {x y : s} (γ : Path x.val y.val) (hmem : ∀ t, γ t ∈ s) :
    (γ.codRestrict hmem).map continuous_subtypeVal = γ := by
  ext t
  simp

/-- The value of `γ.trans δ` at `u` is the value of `γ` at any `v` with `v = 2 * u`. -/
theorem trans_apply_of_eq_two_mul {x y z : X} (γ : Path x y) (δ : Path y z) {u : I}
    (v : I) (hv : (v : ℝ) = 2 * u) : γ.trans δ u = γ v := by
  rw [trans_apply]
  split_ifs with h
  · exact congrArg γ (Subtype.ext hv.symm)
  · exfalso
    linarith [v.property.2]

/-- The value of `γ.trans δ` at `u` is the value of `δ` at any `v` with `v = 2 * u - 1`. -/
theorem trans_apply_of_eq_two_mul_sub_one {x y z : X} (γ : Path x y) (δ : Path y z) {u : I}
    (v : I) (hv : (v : ℝ) = 2 * u - 1) : γ.trans δ u = δ v := by
  rw [trans_apply]
  split_ifs with h
  · have hu' : (u : ℝ) = 1 / 2 := le_antisymm h (by linarith [v.property.1])
    have hv_zero : v = 0 := Subtype.ext (by rw [hv, hu']; norm_num)
    rw [hv_zero, δ.source]
    convert γ.target using 2
    exact Subtype.ext (by norm_num [hu'])
  · exact congrArg δ (Subtype.ext hv.symm)

/-- A subpath of `γ` between two parameters of an interval that `γ` maps into `V` lies in `V`. -/
theorem subpath_apply_mem {x y : X} {γ : Path x y} {V : Set X} {lo hi : I}
    (hγ : ∀ t ∈ Icc lo hi, γ t ∈ V) {a b : I} (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi) (t : I) :
    γ.subpath a b t ∈ V := by
  obtain ⟨s, hs, hst⟩ : γ.subpath a b t ∈ γ '' uIcc a b :=
    range_subpath γ a b ▸ mem_range_self t
  exact hst ▸ hγ s (uIcc_subset_Icc ha hb hs)

/-- The function underlying a subpath is composition with the affine parameter map. -/
@[simp]
theorem coe_subpath {x y : X} (γ : Path x y) (s t : I) :
    ⇑(γ.subpath s t) = γ ∘ Icc.convexComb s t := (rfl)

/-- A subpath of a subpath of `γ` between parameters `r`, `s` of the inner interval `[lo, hi]` is
the subpath of `γ` between their images in `[lo, hi]`, evaluated at the combined parameter. -/
theorem subpath_subpath_apply {x y : X} (γ : Path x y) (lo hi r s t : I) :
    γ.subpath (Icc.convexComb lo hi r) (Icc.convexComb lo hi s) t =
      γ (Icc.convexComb lo hi (Icc.convexComb r s t)) := by
  refine congrArg γ (Subtype.ext ?_)
  simp only [Icc.coe_convexComb]
  ring

/-- Casting the subpath `r → s` of a path `p` in `S` that parametrises `γ` on `[lo, hi]` agrees with
the corestriction to `S` of the corresponding subpath of `γ`. -/
theorem cast_subpath_eq_codRestrict {x y : X} {S : Set X} (γ : Path x y) {lo hi : I}
    {u v : S} (p : Path u v) (hp : ∀ t, (p t : X) = γ (Icc.convexComb lo hi t)) (r s : I) :
    (p.subpath r s).cast
        (Subtype.ext (hp r).symm : (⟨_, hp r ▸ (p r).property⟩ : S) = p r)
        (Subtype.ext (hp s).symm : (⟨_, hp s ▸ (p s).property⟩ : S) = p s) =
      (γ.subpath (Icc.convexComb lo hi r) (Icc.convexComb lo hi s)).codRestrict
        fun t ↦ by
          rw [subpath_subpath_apply, ← hp]
          exact (p _).property := by
  apply Path.ext
  funext t
  apply Subtype.ext
  simp only [cast_coe, codRestrict_coe, coe_subpath, Function.comp_apply]
  rw [hp]
  exact (subpath_subpath_apply γ lo hi r s t).symm

section Conjugation

variable {A : Type*} {x y : A → X}

end Conjugation

section Cancellation

variable {A : Type*} {x y z w : X}

variable [TopologicalSpace A]

end Cancellation

section Family

variable {ι : Type*} [TopologicalSpace ι]

end Family

/-- If every parameter `s` has some `γ ⁻¹' U i` as a neighbourhood, then `γ` can be subdivided
at finitely many monotone times, starting at `0` and ending at `1`, so that the subpath between
any two consecutive times has range in some `U i`. -/
theorem exists_monotone_range_subpath_subset {ι : Type*} {U : ι → Set X} {x y : X}
    (γ : Path x y) (hU : ∀ s, ∃ i, γ ⁻¹' U i ∈ 𝓝 s) :
    ∃ (n : ℕ) (t : Fin (n + 1) → I), t 0 = 0 ∧ t (Fin.last n) = 1 ∧ Monotone t ∧
      ∀ k : Fin n, ∃ i, range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ U i := by
  obtain ⟨t, ht0, ht_mono, ⟨N, hN⟩, ht_cover⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun i ↦ interior (γ ⁻¹' U i))
      (fun i ↦ isOpen_interior)
      (fun s _ ↦ by
        obtain ⟨i, hi⟩ := hU s
        exact mem_iUnion.2 ⟨i, mem_interior_iff_mem_nhds.2 hi⟩)
  refine ⟨N, fun k ↦ t k, by simpa using ht0, by simpa using hN N le_rfl,
    fun a b hab ↦ ht_mono (by simpa using hab), fun k ↦ ?_⟩
  obtain ⟨i, hi⟩ := ht_cover k
  refine ⟨i, ?_⟩
  rw [range_subpath_of_le _ _ _ (ht_mono (by simp))]
  rintro _ ⟨s, hs, rfl⟩
  have hs' : s ∈ γ ⁻¹' U i := interior_subset (hi (by simpa using hs))
  exact hs'

end Path

namespace ContinuousMap.Homotopy

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f₀ f₁ f₂ : C(X, Y)}

/-! ### Paths traced by concatenated and reversed homotopies -/

/-! ### Homotopies between constant maps -/

end ContinuousMap.Homotopy

namespace Path
variable {X : Type*} [TopologicalSpace X] {x y : X}

namespace Homotopic.Quotient

/-- The concatenation identity `Path.Homotopic.mk_subpath_trans_mk_subpath` with endpoints
recast to given points. This cuts a path into pieces with prescribed, named endpoints. -/
theorem subpath_cast_trans {x y : X} (p : Path x y) (a b c : unitInterval) {x₀ x₁ x₂ : X}
    (h₀ : x₀ = p a) (h₁ : x₁ = p b) (h₂ : x₂ = p c) :
    trans (mk ((p.subpath a b).cast h₀ h₁)) (mk ((p.subpath b c).cast h₁ h₂)) =
      mk ((p.subpath a c).cast h₀ h₂) := by
  subst h₀ h₁ h₂
  simp

end Homotopic.Quotient

end Path

namespace Path.Homotopic
variable {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}

namespace Quotient
variable {x₀ x₁ : X}

end Quotient
end Path.Homotopic

section IsPathHomotopyTrivial

variable {X : Type*} [TopologicalSpace X]

end IsPathHomotopyTrivial

section Pasting
variable {X : Type*} [TopologicalSpace X] {n : ℕ}

end Pasting

namespace Path.Homotopic

end Path.Homotopic

namespace TauCeti

end TauCeti
