/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Homotopy/StarConvexComplement.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Topology.Category.TopPair
public import TauCeti.Topology.Homotopy.Punctured.StarConvex

/-!
# The complement of a bounded star-convex set retracts onto a sphere

Let `K` be a subset of a real normed space which contains a point `p`, is star-convex about `p`,
and lies in the open ball `ball p r`. Then the complement `Kᶜ` deformation retracts onto the
sphere `sphere p r`. The retraction is the radial projection `z ↦ p + (r / ‖z - p‖) • (z - p)`,
and the homotopy is the straight line from it to the identity. Every point of such a segment has
the form `p + c • (z - p)` where `c` lies between `1` and `r / ‖z - p‖`. If `c ≥ 1`, the point
`z` lies on the segment from `p` to `p + c • (z - p)`, so star-convexity keeps the latter out of
`K`; if `c ≤ 1`, then `c ≥ r / ‖z - p‖` puts it outside `ball p r`.

In particular the complements of `K` and of `{p}` have the same homotopy type: this is the input
for comparing the relative homology groups `H(X, X ∖ K)` and `H(X, X ∖ {p})` in the local
homology of manifolds.

The same comparison holds inside a set `S` closed under outward radial moves from `p`, that is
with `p + c • (z - p) ∈ S` for `z ∈ S` and `c ≥ 1`, such as a closed half-space whose boundary
hyperplane contains `p`. There the radial projection may leave `S`, so `S \ K` is compared with
`S \ {p}` directly, by the outward push `z ↦ p + max 1 (r / ‖z - p‖) • (z - p)`, which moves
points only away from `p`. For a closed half-space `{x | 0 ≤ f x}` with `f ≠ 0` and `p` on its
boundary, the punctured half-space is star-convex about any interior point, so the complement of
`K` in the half-space is contractible. This is the local model at boundary points of manifolds
with boundary.

## Main declarations

* `StarConvex.complSphereHomotopyEquiv`: the inclusion `sphere p r → Kᶜ` as a homotopy
  equivalence, with the radial projection as homotopy inverse
  (`StarConvex.coe_complSphereHomotopyEquiv_apply`,
  `StarConvex.coe_complSphereHomotopyEquiv_symm_apply`).
* `StarConvex.complRadialHomotopy`: the straight-line deformation from the radial projection to
  the identity of `Kᶜ`.
* `StarConvex.ofHom_complSphereHomotopyEquiv_comp_snd`: the sphere inclusion into `Kᶜ`, followed
  by the subspace map of the pair map `(E, Kᶜ) ⟶ (E, {p}ᶜ)`, is the sphere inclusion into `{p}ᶜ`.
* `StarConvex.diffHomotopyEquivDiffSingleton`: inside a set `S` closed under outward radial moves
  from `p`, the inclusion `S \ K → S \ {p}` as a homotopy equivalence.
* `StarConvex.contractibleSpace_halfSpace_diff`: the complement of `K` in a closed half-space
  whose boundary contains `p` is contractible.

## References

The radial deformation retraction is the standard one; compare Hatcher, *Algebraic Topology*,
Chapter 0, where `ℝⁿ ∖ {0}` is deformation retracted onto the unit sphere by the same formula.

The construction follows the companion construction for punctured star-convex sets in
`TauCeti.Topology.Homotopy.Punctured.StarConvex`, whose `StarConvex.sphereHomotopyEquiv` retracts
`V ∖ {p}` onto a sphere inside `V`; here the sphere lies outside `K` instead, and the radial
projection is the restriction of `TauCeti.radialProjectionToSphere`.
-/

public section

noncomputable section

open CategoryTheory Metric Set unitInterval

namespace StarConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {p : E} {r : ℝ}

/-- A point `p + c • (z - p)` with `z ∉ K` stays outside `K` when `c ≥ 1`, by
star-convexity of `K` about `p`, or when `c ≥ r / ‖z - p‖`, since it then lies outside
`ball p r ⊇ K` provided `z ≠ p`. -/
theorem add_smul_sub_mem_compl (hK : StarConvex ℝ p K) (hKr : K ⊆ ball p r) {z : E}
    (hz : z ∉ K) {c : ℝ} (hc : 1 ≤ c ∨ (r / ‖z - p‖ ≤ c ∧ z ≠ p)) : p + c • (z - p) ∉ K := by
  intro h
  rcases hc with hc | ⟨hc, hzp⟩
  · -- `z` lies on the segment from `p` to `p + c • (z - p)`.
    have hmem := hK.add_smul_sub_mem h (t := c⁻¹) (by positivity) (inv_le_one_of_one_le₀ hc)
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (by positivity), one_smul,
      add_sub_cancel] at hmem
    exact hz hmem
  · have hd : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzp)
    have hr : r ≤ c * ‖z - p‖ := (div_le_iff₀ hd).mp hc
    have hlt := hKr h
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hlt
    exact (le_abs_self c |> (mul_le_mul_of_nonneg_right · hd.le) |> hr.trans |>
      not_lt.mpr) hlt

open TauCeti

/-- The straight-line homotopy from the radial projection onto `sphere p r` to the identity of
`Kᶜ`, for `K` star-convex about `p ∈ K` and contained in `ball p r`. -/
def complRadialHomotopy (hK : StarConvex ℝ p K) (hp : p ∈ K) (hKr : K ⊆ ball p r) :
    ((ContinuousMap.inclusion (sphere_disjoint_ball.mono_right hKr).subset_compl_right).comp
      (complRadialProjection hp (pos_of_mem_ball (hKr hp)))).Homotopy (ContinuousMap.id ↥Kᶜ) where
  toFun x := ⟨p + ((1 - (x.1 : ℝ)) * (r / ‖(x.2 : E) - p‖) + x.1) • ((x.2 : E) - p), by
    have hzp : (x.2 : E) ≠ p := (ne_of_mem_of_not_mem hp x.2.property).symm
    have ht₀ : 0 ≤ (x.1 : ℝ) := x.1.property.1
    have ht₁ : (x.1 : ℝ) ≤ 1 := x.1.property.2
    refine hK.add_smul_sub_mem_compl hKr x.2.property ?_
    rcases le_total 1 (r / ‖(x.2 : E) - p‖) with h | h
    · exact Or.inl (by nlinarith)
    · exact Or.inr ⟨by nlinarith, hzp⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hsub : Continuous fun x : I × ↥Kᶜ ↦ (x.2 : E) - p :=
      (continuous_subtypeVal.comp continuous_snd).sub continuous_const
    have ht : Continuous fun x : I × ↥Kᶜ ↦ (x.1 : ℝ) :=
      continuous_subtypeVal.comp continuous_fst
    have hdiv : Continuous fun x : I × ↥Kᶜ ↦ r / ‖(x.2 : E) - p‖ :=
      continuous_const.div hsub.norm fun x ↦
        norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem hp x.2.property).symm)
    exact continuous_const.add ((((continuous_const.sub ht).mul hdiv).add ht).smul hsub)
  map_zero_left z := by
    ext
    simp
  map_one_left z := by
    ext
    simp

/-- **The complement of a bounded star-convex set is homotopy equivalent to a sphere.** If `K`
contains `p`, is star-convex about `p` and lies in `ball p r`, then the inclusion
`sphere p r → Kᶜ` is a homotopy equivalence; its homotopy inverse is the radial projection
`z ↦ p + (r / ‖z - p‖) • (z - p)`. -/
def complSphereHomotopyEquiv (hK : StarConvex ℝ p K) (hp : p ∈ K) (hKr : K ⊆ ball p r) :
    ContinuousMap.HomotopyEquiv (sphere p r) ↥Kᶜ where
  toFun := ContinuousMap.inclusion (sphere_disjoint_ball.mono_right hKr).subset_compl_right
  invFun := complRadialProjection hp (pos_of_mem_ball (hKr hp))
  left_inv := by
    -- The radial projection fixes the sphere pointwise.
    convert ContinuousMap.Homotopic.refl (ContinuousMap.id (sphere p r))
    ext x
    have hx : ‖(x : E) - p‖ = r := by simpa [dist_eq_norm] using x.property
    simp [hx, div_self (pos_of_mem_ball (hKr hp)).ne']
  right_inv := ⟨hK.complRadialHomotopy hp hKr⟩

/-- The homotopy equivalence `StarConvex.complSphereHomotopyEquiv` is the inclusion of the
sphere. -/
@[simp]
theorem coe_complSphereHomotopyEquiv_apply (hK : StarConvex ℝ p K) (hp : p ∈ K)
    (hKr : K ⊆ ball p r) (x : sphere p r) :
    (hK.complSphereHomotopyEquiv hp hKr x : E) = x :=
  (rfl)

/-- The sphere inclusion `sphere p r → E ∖ K` of `StarConvex.complSphereHomotopyEquiv`, followed by
the inclusion `E ∖ K ⊆ E ∖ {p}`, is the sphere inclusion `sphere p r → E ∖ {p}`. This identifies
the subspace map of `(E, E ∖ K) ⟶ (E, E ∖ {p})` up to two homotopy equivalences. -/
theorem ofHom_complSphereHomotopyEquiv_comp_snd (hK : StarConvex ℝ p K) (hp : p ∈ K)
    (hKr : K ⊆ ball p r) :
    (TopCat.ofHom (hK.complSphereHomotopyEquiv hp hKr).toFun :
        TopCat.of (sphere p r) ⟶ (TopPair.ofSubset (Kᶜ : Set (TopCat.of E))).snd) ≫
      TopPair.Hom.snd (TopPair.ofSubsetMap (𝟙 (TopCat.of E)) (B := Kᶜ) (B' := {p}ᶜ)
        (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hp))) =
      TopCat.ofHom ((starConvex_singleton p).complSphereHomotopyEquiv rfl
        (Set.singleton_subset_iff.2 (hKr hp))).toFun := by
  ext z
  exact Subtype.ext <| (TopPair.ofSubsetMap_snd_apply _ _ _).trans <|
    (hK.coe_complSphereHomotopyEquiv_apply hp hKr z).trans
      ((starConvex_singleton p).coe_complSphereHomotopyEquiv_apply rfl
        (Set.singleton_subset_iff.2 (hKr hp)) z).symm

end StarConvex

/-! ### Complements inside sets closed under outward radial moves -/

namespace StarConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K S T : Set E} {p : E} {r : ℝ}

open TauCeti

end StarConvex
