/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicGeometry/WeilDivisor/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Topology.Separation.Basic

/-!
# Weil divisors as finite integer combinations of points

This file provides the purely combinatorial part of the theory: Weil divisors are finite formal
integer sums of points. The scheme-theoretic predicates which decide which points are
codimension-one points, the principal-divisor map, and the comparison with Cartier divisors are not
part of this file.

The API here records the free-abelian-group operations: point divisors, effectivity, pushforward of
formal sums along a map of point sets, and both the unweighted degree and the weighted degree used
for curves over a field. It also packages the degree-zero subgroups of `WeilDivisor X`, which are
the codomains of the degree-corrected representatives and of the restricted pushforwards. When the
points form a `T1` space, a divisor vanishes on a punctured neighbourhood of every point, since its
support is finite.

## Main definitions

* `WeilDivisor X`: finite formal integer sums of points of `X`, with `coeff` and `ofPoint`.
* Effective divisors are those with `0 ≤ D` in the coefficientwise order (`nonneg_iff`); they
  form the submonoid `AddSubmonoid.nonneg (WeilDivisor X)`.
* `pushforward`, `pullback`: change of the point set along a map, respectively an injective map.
  `coeff_pushforward_of_injective` gives the coefficient at each image point for an injective map.
  `pushforward_pullback_of_support_subset` recovers divisors supported in the range of the map.
* `degree`, `weightedDegree`, `degreeZeroSubgroup`, `weightedDegreeZeroSubgroup`: the degrees and
  their kernels.
* `pointDifference`, `weightedPointBaseDifference`: the divisors `[x] - [y]` and
  `[x] - w x • [x₀]`. The first has degree zero; the second has weighted degree zero when
  `w x₀ = 1`.
* `weightedAbelJacobiDegreeZeroDivisor`: the degree-corrected representative of a divisor, as an
  additive map to `weightedDegreeZeroSubgroup w` (not to `WeilDivisor X`), for a base point with
  `w x₀ = 1`.
* `pushforwardDegreeZero`, `pushforwardWeightedDegreeZero`: pushforward restricted to the
  degree-zero subgroups.

For a curve over `k`, the intended weighted degree has weight
`x ↦ [κ(x) : k]`; this file only supplies the formal finite-sum operation against an arbitrary
integer-valued weight.
-/

public section

namespace TauCeti

namespace AlgebraicGeometry

/-- A Weil divisor on a type of points `X` is a finite formal integer sum of points of `X`. -/
abbrev WeilDivisor (X : Type*) : Type _ :=
  X →₀ ℤ

namespace WeilDivisor

variable {X Y Z : Type*}

noncomputable section

/-- The coefficient of a point in a Weil divisor. -/
@[expose] def coeff (D : WeilDivisor X) (x : X) : ℤ :=
  D x

/-- The coefficient of `x` is the underlying finitely supported function evaluated at `x`.
Use this equation to transfer evaluation lemmas from `Finsupp`. -/
lemma coeff_eq_apply (D : WeilDivisor X) (x : X) : D.coeff x = D x :=
  (rfl)

@[simp]
lemma coeff_zero (x : X) : coeff (0 : WeilDivisor X) x = 0 :=
  rfl

@[simp]
lemma coeff_add (D E : WeilDivisor X) (x : X) :
    coeff (D + E) x = coeff D x + coeff E x :=
  rfl

@[simp]
lemma coeff_sub (D E : WeilDivisor X) (x : X) :
    coeff (D - E) x = coeff D x - coeff E x :=
  rfl

/-- The coefficient of an integer multiple of a Weil divisor is the corresponding multiple of
the coefficient. -/
@[simp]
lemma coeff_zsmul (n : ℤ) (D : WeilDivisor X) (x : X) :
    coeff (n • D) x = n * coeff D x :=
  rfl

@[ext]
lemma ext {D E : WeilDivisor X} (h : ∀ x, coeff D x = coeff E x) : D = E :=
  Finsupp.ext h

/-- A point lies in the support of a Weil divisor exactly when its coefficient is nonzero. This
is the `coeff`-level restatement of `Finsupp.mem_support_iff`. -/
@[grind =]
lemma mem_support_iff {D : WeilDivisor X} {x : X} : x ∈ D.support ↔ coeff D x ≠ 0 :=
  Finsupp.mem_support_iff

open scoped Topology in
/-- A Weil divisor on a `T1` space vanishes on a punctured neighbourhood of every point, since
its support is finite. -/
lemma eventually_eq_zero_nhdsNE [TopologicalSpace X] [T1Space X] (D : WeilDivisor X) (x : X) :
    ∀ᶠ y in 𝓝[≠] x, D y = 0 :=
  (D.support.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite x)).mono
    fun _ hy ↦ Finsupp.notMem_support_iff.1 hy

/-- The prime/point divisor supported at a single point with coefficient `1`. -/
noncomputable def ofPoint (x : X) : WeilDivisor X :=
  Finsupp.single x 1

@[simp]
lemma coeff_ofPoint_self (x : X) : coeff (ofPoint x) x = 1 :=
  Finsupp.single_eq_same

@[simp]
lemma coeff_ofPoint_of_ne {x y : X} (h : y ≠ x) : coeff (ofPoint x) y = 0 :=
  Finsupp.single_eq_of_ne h

/-- The scaled point divisor `b • ofPoint a` is the single spike `Finsupp.single a b`. This is the
`ofPoint`/`Finsupp.single` bridge in its integer-scaled form, shared by the divisor files that
expand a divisor into its point contributions. -/
lemma single_eq_zsmul_ofPoint (a : X) (b : ℤ) :
    (Finsupp.single a b : WeilDivisor X) = b • ofPoint a :=
  (Finsupp.smul_single_one a b).symm

/-- An effective divisor has nonnegative coefficients. -/
lemma coeff_nonneg {D : WeilDivisor X} (hD : 0 ≤ D) (x : X) : 0 ≤ coeff D x :=
  hD x

/-- A nonzero effective divisor has some point with positive coefficient. -/
lemma exists_pos_coeff_of_ne_zero {D : WeilDivisor X} (hD : 0 ≤ D) (hD0 : D ≠ 0) :
    ∃ x, 0 < coeff D x := by
  by_contra! h
  exact hD0 (le_antisymm h hD)

/-- The divisor of a single point is effective. -/
@[simp]
lemma ofPoint_nonneg (x : X) : 0 ≤ ofPoint x :=
  Finsupp.single_nonneg.2 zero_le_one

/-- A property of divisors that holds for `0` and is unchanged by adding a point holds for every
divisor. Divisors are finitely supported, so each is reached from `0` by adding and removing
points. -/
lemma induction_add_ofPoint {P : WeilDivisor X → Prop} (zero : P 0)
    (add_ofPoint : ∀ D x, P (D + ofPoint x) ↔ P D) (D : WeilDivisor X) : P D := by
  induction D using Finsupp.induction with
  | zero => exact zero
  | single_add a b f _ _ ih =>
    rw [add_comm, single_eq_zsmul_ofPoint]
    clear * - ih add_ofPoint
    induction b using Int.induction_on with
    | zero => rwa [zero_smul, add_zero]
    | succ n ihn => rwa [add_one_zsmul, ← add_assoc, add_ofPoint]
    | pred n ihn => rwa [← add_ofPoint, add_assoc, ← add_one_zsmul, sub_add_cancel]

/-- The unweighted degree of a Weil divisor, summing its coefficients.  On a curve over a
non-algebraically-closed field, use `weightedDegree` with residue-field degrees instead. -/
@[expose] noncomputable def degree : WeilDivisor X →+ ℤ :=
  Finsupp.degree

lemma degree_apply (D : WeilDivisor X) : degree D = ∑ x ∈ D.support, D x :=
  rfl

/-- The degree of the divisor of a finitely supported function `f : X → ℤ` is `∑ᶠ x, f x`. -/
lemma degree_ofSupportFinite {f : X → ℤ} (hf : (Function.support f).Finite) :
    degree (Finsupp.ofSupportFinite f hf) = ∑ᶠ x, f x := by
  rw [degree_apply, Finsupp.ofSupportFinite_support, Finsupp.ofSupportFinite_coe,
    finsum_eq_sum f hf]

@[simp]
lemma degree_ofPoint (x : X) : degree (ofPoint x) = 1 := by
  simp [degree, ofPoint, Finsupp.degree_single]

/-- The weighted degree of a Weil divisor against an integer-valued weight on points.

For a curve over `k`, the intended weight is `x ↦ [κ(x) : k]`. -/
noncomputable def weightedDegree (w : X → ℤ) : WeilDivisor X →+ ℤ :=
  Finsupp.weight w

/-- The weighted degree is Mathlib's `Finsupp.weight`: rewrite with this lemma to use the
`Finsupp.weight` API. -/
lemma weightedDegree_eq_weight (w : X → ℤ) : weightedDegree w = Finsupp.weight w :=
  (rfl)

lemma weightedDegree_apply (w : X → ℤ) (D : WeilDivisor X) :
    weightedDegree w D = D.sum fun x n => n * w x := by
  simp only [weightedDegree_eq_weight, Finsupp.weight_apply, smul_eq_mul]

/-- An effective divisor has nonnegative weighted degree when the weights are nonnegative on its
support. -/
lemma weightedDegree_nonneg {w : X → ℤ} {D : WeilDivisor X} (hw : ∀ x ∈ D.support, 0 ≤ w x)
    (hD : 0 ≤ D) : 0 ≤ weightedDegree w D := by
  rw [weightedDegree_apply]
  exact Finsupp.sum_nonneg fun x hx => mul_nonneg (coeff_nonneg hD x) (hw x hx)

/-- With strictly positive weights on the support, an effective divisor has weighted degree
zero iff it is zero. -/
lemma weightedDegree_eq_zero_iff_of_pos_on_support {w : X → ℤ}
    {D : WeilDivisor X} (hD : 0 ≤ D) (hw : ∀ x ∈ D.support, 0 < w x) :
    weightedDegree w D = 0 ↔ D = 0 := by
  refine ⟨fun hdeg ↦ by_contra fun hD0 ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨x, hxpos⟩ := exists_pos_coeff_of_ne_zero hD hD0
  have hxs : x ∈ D.support := mem_support_iff.mpr hxpos.ne'
  rw [weightedDegree_apply] at hdeg
  exact (Finsupp.sum_pos' (g := fun y n ↦ n * w y)
    (fun y hy ↦ mul_nonneg (coeff_nonneg hD y) (hw y hy).le)
    ⟨x, hxs, mul_pos hxpos (hw x hxs)⟩).ne' hdeg

/-- With strictly positive weights, an effective divisor has weighted degree zero iff it is
zero. -/
lemma weightedDegree_eq_zero_iff_of_pos {w : X → ℤ} (hw : ∀ x, 0 < w x)
    {D : WeilDivisor X} (hD : 0 ≤ D) :
    weightedDegree w D = 0 ↔ D = 0 :=
  weightedDegree_eq_zero_iff_of_pos_on_support hD fun x _ => hw x

@[simp]
lemma weightedDegree_one_eq_degree (D : WeilDivisor X) :
    weightedDegree (fun _ : X => (1 : ℤ)) D = degree D := by
  rw [weightedDegree, degree, Finsupp.degree_eq_weight_one]

/-- An effective divisor has nonnegative degree. -/
lemma degree_nonneg {D : WeilDivisor X} (hD : 0 ≤ D) : 0 ≤ degree D := by
  simpa using
    weightedDegree_nonneg (w := fun _ : X => (1 : ℤ)) (fun _ _ => zero_le_one) hD

/-- An effective divisor has degree zero iff it is zero. -/
lemma degree_eq_zero_iff {D : WeilDivisor X} (hD : 0 ≤ D) : degree D = 0 ↔ D = 0 := by
  simpa using
    weightedDegree_eq_zero_iff_of_pos (w := fun _ : X => (1 : ℤ)) (fun _ => zero_lt_one) hD

/-! ### Degree-corrected point divisors -/

end

end WeilDivisor

end AlgebraicGeometry

end TauCeti
