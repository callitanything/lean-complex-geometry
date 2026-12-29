/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/PartitionOfUnity/Square.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Square partitions of unity

A *square partition of unity* of a set `s` in a smooth real manifold is a locally finite family of
nonnegative smooth functions `χ i` with `∑ᶠ i, χ i x ^ 2 = 1` for `x ∈ s`. Square partitions are
the natural way to glue operators symmetrically: if each `P i` is formally self-adjoint, so is
`∑ i, χ i P i χ i`, and when every `P i` is the identity this sum is the identity on functions
supported in `s`. An ordinary partition of unity `ρ` would instead lead to the asymmetric
expression `∑ i, ρ i P i`.

The square roots `√(ρ i)` of a smooth partition of unity need not be smooth, so square partitions
are obtained by normalizing instead. For a smooth partition of unity `ρ` of `s`, put

`D x = ∑ᶠ j, ρ j x ^ 2 + (1 - ∑ᶠ j, ρ j x) ^ 2`.

This is a smooth and everywhere positive function: if `∑ᶠ j, ρ j x ^ 2 = 0` then every `ρ j x`
vanishes, and the second term equals `1`. Hence `χ i = ρ i / √D` is smooth, with the same support
as `ρ i`, and `∑ᶠ i, χ i x ^ 2 = (∑ᶠ i, ρ i x ^ 2) / D x ≤ 1`, with equality on `s` where
`∑ᶠ j, ρ j x = 1`. On `s` the normalization is the familiar `χ i = ρ i / √(∑ᶠ j, ρ j ^ 2)`; the
second summand of `D` only keeps `D` positive off `s`, where the sum of squares may vanish.

## Main definitions and results

* `SmoothPartitionOfUnity.sqrtNormalized`: the normalized functions `ρ i / √D`.
* `SmoothPartitionOfUnity.sum_sq_sqrtNormalized_eq_one`: their squares sum to one on `s`.
* `SmoothPartitionOfUnity.support_sqrtNormalized`: they have the same supports as `ρ`, so they
  are subordinate to every cover `ρ` is subordinate to
  (`SmoothPartitionOfUnity.IsSubordinate.tsupport_sqrtNormalized_subset`).
* `SmoothPartitionOfUnity.sqNormalized`: the smooth partition of unity of `s` formed by their
  squares (`SmoothPartitionOfUnity.sqNormalized_apply`); conversely `sqrtNormalized` is its
  pointwise square root (`SmoothPartitionOfUnity.sqrtNormalized_eq_sqrt_sqNormalized`).
* `SmoothPartitionOfUnity.exists_isSubordinate_sq`: on a Hausdorff σ-compact finite-dimensional
  manifold, every open cover of a closed set `s` has a subordinate smooth partition of unity of
  `s` whose functions are squares of nonnegative smooth functions.
* `IsCompact.exists_sum_sq_eq_one`: on a Hausdorff finite-dimensional manifold, not necessarily
  σ-compact, a compact set `K` has finitely many smooth functions with compact supports subordinate
  to given neighbourhoods of the points of `K`, whose squares add up to one on `K`.
-/

public section

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

universe u

namespace SmoothPartitionOfUnity

variable {ι E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {s : Set M}
  (ρ : SmoothPartitionOfUnity ι I M s)

/-- The supports of the squares of a smooth partition of unity are locally finite. -/
private theorem locallyFinite_support_sq :
    LocallyFinite fun i ↦ support fun x ↦ ρ i x ^ 2 := by
  simpa only [support_pow _ two_ne_zero] using ρ.locallyFinite

private theorem hasFiniteSupport_sq (x : M) : (support fun i ↦ ρ i x ^ 2).Finite :=
  (ρ.locallyFinite_support_sq).point_finite x

/-- If the squares of a partition of unity sum to zero at `x`, every function vanishes at `x`. -/
private theorem eq_zero_of_sum_sq_eq_zero {x : M} (h : ∑ᶠ j, ρ j x ^ 2 = 0) (i : ι) :
    ρ i x = 0 := by
  rw [finsum_eq_sum _ (ρ.hasFiniteSupport_sq x),
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _] at h
  by_contra hi
  exact pow_ne_zero 2 hi (h i (by simpa using hi))

/-- The normalizing function `∑ᶠ j, ρ j x ^ 2 + (1 - ∑ᶠ j, ρ j x) ^ 2` is positive. -/
private theorem normalizer_pos (x : M) :
    0 < ∑ᶠ j, ρ j x ^ 2 + (1 - ∑ᶠ j, ρ j x) ^ 2 := by
  rcases (finsum_nonneg fun j ↦ sq_nonneg (ρ j x)).eq_or_lt with h | h
  · simp [ρ.eq_zero_of_sum_sq_eq_zero h.symm]
  · positivity

private theorem contMDiff_normalizer :
    ContMDiff I 𝓘(ℝ) ∞ fun x ↦ ∑ᶠ j, ρ j x ^ 2 + (1 - ∑ᶠ j, ρ j x) ^ 2 :=
  (contMDiff_finsum (fun j ↦ (ρ j).contMDiff.pow 2) ρ.locallyFinite_support_sq).add
    ((contMDiff_const.sub ρ.contMDiff_sum).pow 2)

private theorem contMDiff_sqrt_normalizer :
    ContMDiff I 𝓘(ℝ) ∞ fun x ↦ √(∑ᶠ j, ρ j x ^ 2 + (1 - ∑ᶠ j, ρ j x) ^ 2) := fun x ↦
  (Real.contDiffAt_sqrt (ρ.normalizer_pos x).ne').comp_contMDiffAt
    (f := fun x ↦ ∑ᶠ j, ρ j x ^ 2 + (1 - ∑ᶠ j, ρ j x) ^ 2) (ρ.contMDiff_normalizer x)

/-- The functions `ρ i / √(∑ᶠ j, ρ j ^ 2 + (1 - ∑ᶠ j, ρ j) ^ 2)` obtained by normalizing a smooth
partition of unity `ρ` of `s`. They are smooth, nonnegative, have the same supports as `ρ`, and
their squares sum to one on `s` (`SmoothPartitionOfUnity.sum_sq_sqrtNormalized_eq_one`). -/
def sqrtNormalized (i : ι) : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun x ↦ ρ i x / √(∑ᶠ j, ρ j x ^ 2 + (1 - ∑ᶠ j, ρ j x) ^ 2),
    (ρ i).contMDiff.div₀ ρ.contMDiff_sqrt_normalizer
      fun x ↦ (Real.sqrt_pos.2 (ρ.normalizer_pos x)).ne'⟩

/-- Unfolding `SmoothPartitionOfUnity.sqrtNormalized`. -/
theorem sqrtNormalized_apply (i : ι) (x : M) :
    ρ.sqrtNormalized i x = ρ i x / √(∑ᶠ j, ρ j x ^ 2 + (1 - ∑ᶠ j, ρ j x) ^ 2) :=
  (rfl)

/-- A normalized function vanishes exactly where the original function does. -/
@[simp]
theorem sqrtNormalized_eq_zero_iff {i : ι} {x : M} : ρ.sqrtNormalized i x = 0 ↔ ρ i x = 0 := by
  rw [sqrtNormalized_apply, div_eq_zero_iff,
    or_iff_left (Real.sqrt_pos.2 (ρ.normalizer_pos x)).ne']

/-- Normalizing does not change supports. -/
@[simp]
theorem support_sqrtNormalized (i : ι) : support (ρ.sqrtNormalized i) = support (ρ i) :=
  Set.ext fun _ ↦ not_congr ρ.sqrtNormalized_eq_zero_iff

@[simp]
theorem tsupport_sqrtNormalized (i : ι) : tsupport (ρ.sqrtNormalized i) = tsupport (ρ i) := by
  rw [tsupport, support_sqrtNormalized, tsupport]

/-- The sum of the squares of the normalized functions is the sum of the squares of `ρ` divided by
the normalizer `∑ᶠ j, ρ j ^ 2 + (1 - ∑ᶠ j, ρ j) ^ 2`. -/
theorem sum_sq_sqrtNormalized (x : M) :
    ∑ᶠ i, ρ.sqrtNormalized i x ^ 2 =
      (∑ᶠ j, ρ j x ^ 2) / (∑ᶠ j, ρ j x ^ 2 + (1 - ∑ᶠ j, ρ j x) ^ 2) := by
  simp_rw [sqrtNormalized_apply, div_pow, Real.sq_sqrt (ρ.normalizer_pos x).le, div_eq_mul_inv]
  exact (finsum_mul _ _).symm

/-- The squares of the normalized functions sum to one on `s`. -/
theorem sum_sq_sqrtNormalized_eq_one {x : M} (hx : x ∈ s) :
    ∑ᶠ i, ρ.sqrtNormalized i x ^ 2 = 1 := by
  rw [sum_sq_sqrtNormalized, ρ.sum_eq_one hx, sub_self, zero_pow two_ne_zero, add_zero,
    div_self]
  intro h
  simpa [ρ.eq_zero_of_sum_sq_eq_zero h] using ρ.sum_eq_one hx

variable {ρ}

/-- The normalized functions are subordinate to every cover `ρ` is subordinate to. -/
theorem IsSubordinate.tsupport_sqrtNormalized_subset {U : ι → Set M} (hρ : ρ.IsSubordinate U)
    (i : ι) : tsupport (ρ.sqrtNormalized i) ⊆ U i := by
  simpa using hρ i

end SmoothPartitionOfUnity

/-- **A finite square partition of unity of a compact set.** Let `K` be a compact subset of a
Hausdorff manifold modelled on a finite-dimensional space, and `U x` a neighbourhood of `x` for
every `x ∈ K`. There are finitely many points `cᵢ` and smooth functions `gᵢ` with compact supports
in `U cᵢ` such that `∑ᵢ gᵢ² = 1` on `K`. -/
theorem IsCompact.exists_sum_sq_eq_one {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type u}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {K : Set M}
    (hK : IsCompact K) {U : M → Set M} (hU : ∀ x ∈ K, U x ∈ 𝓝 x) :
    ∃ (ι : Type u) (_ : Fintype ι) (c : ι → M) (g : ι → C^∞⟮I, M; 𝓘(ℝ), ℝ⟯),
      (∀ i, IsCompact (tsupport (g i)) ∧ tsupport (g i) ⊆ U (c i)) ∧
        ∀ x ∈ K, ∑ i, g i x ^ 2 = 1 := by
  obtain ⟨ι, _, f, hf⟩ := hK.exists_smoothBumpCovering_isSubordinate I hU
  set ρ := f.toSmoothPartitionOfUnity
  -- The normalized square roots of the partition of unity of the bump covering are supported in
  -- the compact supports of the bump functions.
  have hρ (i : ι) : tsupport (ρ.sqrtNormalized i) ⊆ tsupport (f i) := by
    rw [SmoothPartitionOfUnity.tsupport_sqrtNormalized]
    exact closure_mono (f.support_toSmoothPartitionOfUnity_subset i)
  refine ⟨ι, inferInstance, f.c, ρ.sqrtNormalized, fun i ↦
    ⟨(f i).hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _) (hρ i),
      (hρ i).trans (hf i)⟩, fun x hx ↦ ?_⟩
  rw [← finsum_eq_sum_of_fintype]
  exact ρ.sum_sq_sqrtNormalized_eq_one hx
