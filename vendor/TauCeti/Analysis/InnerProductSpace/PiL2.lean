/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/PiL2.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Data.Fin.Tuple.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Fibrewise sums of Euclidean coordinates

A map `f : ι → κ` of finite index types coarsens a Euclidean coordinate system: the coordinates
of a vector indexed by `ι` are merged into the groups cut out by the fibres of `f`, one group
summed into each coordinate of a vector indexed by `κ`.  This is Mathlib's `FunOnFinite.map`,
here read through `EuclideanSpace.equiv` so that it acts on Euclidean space, where it is again
continuous and measurable. The coordinates may be real or complex; measurability uses the
Borel measurable structure on the scalar field.

## Main definitions

* `TauCeti.euclideanFiberSum` sums the coordinates of a Euclidean vector over each fibre of a map
  of index types.

## Additional results

* `TauCeti.hasCompactSupport_of_eq_zero_of_notMem_coordinate_Icc`: a function on real Euclidean
  space vanishing wherever some coordinate leaves its interval, so outside a coordinate box, has
  compact support.
* `EuclideanSpace.equiv_apply`: `EuclideanSpace.equiv` reads a vector as its coordinates.
* `EuclideanSpace.dotProduct_ofLp_self`: the coordinate dot product of a real Euclidean vector
  with itself is its squared norm.
* `EuclideanSpace.measurableSet_setOf_forall_pos`: the real positive orthant is measurable.
* `EuclideanSpace.ext_continuousLinearMap_single`: continuous linear maps on Euclidean space are
  determined by their values on the standard basis vectors.
* `EuclideanSpace.add_sub_smul_single_apply`: the point `x + (t - xᵢ) eᵢ` is `x` with its `i`-th
  coordinate replaced by `t`; the map `t ↦ x + (t - xᵢ) eᵢ` is `1`-Lipschitz
  (`EuclideanSpace.lipschitzWith_add_sub_smul_single`).
* `EuclideanSpace.toLp_insertNth_eq_add_sub_smul_single`: inserting `t` as the `i`-th coordinate
  is moving the point with `i`-th coordinate `s` along the `i`-th axis.
* `EuclideanSpace.posDef_iff_of_forall_eq_sum_mul_sq`: a quadratic form that is diagonal in the
  real Euclidean coordinates is positive definite exactly when all of its weights are positive.
* `EuclideanSpace.sqrt_card_pos`: the square root of the dimension is positive.
* `EuclideanSpace.isBigO_apply_div_norm`: a real Euclidean coordinate divided by the norm,
  `x j / ‖x‖`, is `O(1)` along any filter.
* `EuclideanSpace.abs_apply_le_norm`: a real Euclidean coordinate is bounded in absolute value by
  the norm.
* `EuclideanSpace.surjective_proj`: every coordinate projection is surjective.
* `EuclideanSpace.toDual_symm_proj`: the Riesz representative of the coordinate projection
  `x ↦ xᵢ` is the basis vector `eᵢ`.
* `EuclideanSpace.toDual_symm_apply`: the coordinates of the Riesz representative of a real linear
  functional `φ` are its values `φ(eᵢ)` on the standard basis, so that `‖φ‖² = ∑ᵢ φ(eᵢ)²`
  (`EuclideanSpace.norm_sq_eq_sum_apply_single_sq`) and the quadratic form of a matrix `A` at the
  Riesz representative is `∑ᵢⱼ Aᵢⱼ φ(eᵢ) φ(eⱼ)` (`Matrix.toQuadraticForm'_toDual_symm`).
* `EuclideanSpace.toLp_mem_sphere_zero_one_iff`: a real vector lies on the unit sphere exactly
  when its dot product with itself is `1`.
* `EuclideanSpace.dotProduct_ofLp_self_eq_one_of_mem_sphere`: the coordinates of a point of the
  unit sphere have dot product `1` with themselves.
* `EuclideanSpace.norm_fin_one`: the norm on `ℝ¹` is the absolute value of the coordinate.
* `EuclideanSpace.dist_fin_one`: the distance on `ℝ¹` is the distance of the coordinates.
* `EuclideanSpace.mem_sphere_fin_one`, `EuclideanSpace.mem_ball_fin_one`: spheres and open balls
  of `ℝ¹` in terms of the coordinate.
* `EuclideanSpace.norm_sq_fin_two`: the squared norm on `ℝ²` is `x₀² + x₁²`.
* `EuclideanSpace.sq_add_sq_add_sq_of_mem_sphere`: the coordinates of a point of the unit sphere
  of `ℝ³` satisfy `x₀² + x₁² + x₂² = 1`.
* `EuclideanSpace.apply_one_eq_zero_and_apply_two_eq_zero_iff_of_mem_sphere`: a point of the unit
  sphere of `ℝ³` lies on the first coordinate axis exactly when its first coordinate is `±1`.
* `EuclideanSpace.sum_mul_dist_basisFun_le_sqrt`: a point of the standard simplex is, on average
  over the vertices weighted by its coordinates, at distance at most `√(1 - ‖x‖ ^ 2)` from them.
* `EuclideanSpace.abs_sub_sum_mul_basisFun_le_sqrt`: consequently a `K`-Lipschitz function at a
  point of the standard simplex is within `K * √(1 - ‖x‖ ^ 2)` of the coordinate-weighted average
  of its values at the vertices.
* `EuclideanSpace.abs_sub_le_sqrt_two_mul_norm`: a difference `v i - v j` of two coordinates of a
  real Euclidean vector is at most `√2 * ‖v‖` in absolute value, with equality at `v = eᵢ - eⱼ`
  for `i ≠ j` (`EuclideanSpace.abs_sub_eq_sqrt_two_mul_norm_single_sub_single`).
* `EuclideanSpace.norm_single_one_sub_single_one`: the difference `e_j - e_i` of two distinct
  standard basis vectors has norm `√2`.
* `EuclideanSpace.mem_orthogonal_singleton_toLp_one_iff`: a vector is orthogonal to the constant
  vector `1` exactly when its coordinates sum to zero.
* `EuclideanSpace.consEquivL`: splitting off the first coordinate identifies `𝕜ⁿ⁺¹` with
  `𝕜 × 𝕜ⁿ`.
* `EuclideanSpace.inner_consEquivL_zero`: the inner product with a vector `(0, ν)` of
  `𝕜 × 𝕜ⁿ` only sees the last `n` coordinates.
* `EuclideanSpace.consPiEquivL`: the same splitting onto `𝕜 × (Fin n → 𝕜)`, linear over any ring of
  scalars acting on `𝕜`.
* `TauCeti.euclideanPlaneEquivProdL`: the coordinates of the real Euclidean plane as a
  continuous linear equivalence onto `ℝ × ℝ`.
* `EuclideanSpace.finTwoEquivProd`: the two coordinates identify `𝕜²` isometrically with the `L²`
  product `WithLp 2 (𝕜 × 𝕜)`.
* `EuclideanSpace.nonempty_linearIsometry_iff_finrank_le`: a finite-dimensional inner product
  space embeds isometrically into `EuclideanSpace 𝕜 ι` exactly when its dimension is at most the
  cardinality of `ι`.
* `EuclideanSpace.exists_norm_eq_and_inner_eq`: consequently a finite family `ι → E` of vectors has
  a copy in `EuclideanSpace 𝕜 ι` with the same norms and mutual inner products.
* `EuclideanSpace.sumEquivProd_apply_fst` and `EuclideanSpace.sumEquivProd_apply_snd`: the
  coordinates of the two blocks of `EuclideanSpace.sumEquivProd`.
* `EuclideanSpace.inner_finAddEquivProd_symm_mk_zero` and
  `EuclideanSpace.inner_finAddEquivProd_symm_zero_mk`: pairing `ζ ∈ 𝕜ⁿ⁺ᵐ` with a vector supported
  in one block of `EuclideanSpace.finAddEquivProd` only sees the corresponding block of `ζ`.
* `EuclideanSpace.sumComplEquivProd`: splitting the coordinates along a predicate `p` identifies
  `EuclideanSpace 𝕜 ι` with `EuclideanSpace 𝕜 {i // p i} × EuclideanSpace 𝕜 {i // ¬p i}`.
* `EuclideanSpace.finsetComplEquivProd`: splitting the coordinates of `𝕜ⁿ` into those outside a
  set `Z` of `k` coordinates and those in `Z`, each enumerated in increasing order, identifies
  `𝕜ⁿ` with `𝕜ⁿ⁻ᵏ × 𝕜ᵏ`.
* `EuclideanSpace.take`: the first `m` coordinates of a point of `𝕜ⁿ`, a left inverse of the
  zero extension `LinearIsometry.piLpExtendByZero` along `Fin.castLEEmb`, and its adjoint
  (`EuclideanSpace.adjoint_piLpExtendByZero_castLEEmb_apply`).
* `EuclideanSpace.finCastLEEquiv`: the first `m` coordinates of `𝕜ⁿ`, indexed by `Fin m`, as the
  first factor of the splitting along `j < m`.
* `OrthonormalBasis.singleton_repr_symm`: the inverse coordinate equivalence of
  `OrthonormalBasis.singleton` evaluates at `default`.
* `EuclideanSpace.finrank_subtype_val_lt` and `EuclideanSpace.finrank_subtype_not_val_lt`: the two
  factors of the splitting of `𝕜ⁿ` along `j < m` have dimensions `m` and `n - m`.
* `TauCeti.euclideanLinearEquivHom 𝕜 ι`: a unitary transformation of `EuclideanSpace 𝕜 ι` as a
  linear automorphism of `ι → 𝕜`.
* `LinearEquiv.toEuclideanIsometry`: a linear automorphism of `ι → 𝕜` preserving the Euclidean
  norm, as a linear isometric automorphism of `EuclideanSpace 𝕜 ι`.
* `PiLp.inner_single_left`, `PiLp.inner_single_right`: the inner product against `PiLp.single 2 i v`
  extracts the `i`-th coordinate inner product.
* `PiLp.adjoint_singleCLM`, `PiLp.adjoint_proj`: the coordinate inclusion into a Hilbert sum and
  the coordinate projection are adjoint to each other.
* `LinearIsometry.adjoint_piLpExtendByZero_apply`: the adjoint of the zero extension along an
  embedding `f : ι ↪ κ` reads off the coordinates in the range of `f`.
* `EuclideanSpace.basisFun_toBasis_constrL_apply`:
  `(EuclideanSpace.basisFun ι 𝕜).toBasis.constrL y g` expands as `∑ i, g i • y i`.
* `EuclideanSpace.truncVec` and `EuclideanSpace.tailVec`: coordinatewise truncation to `[-t, t]`
  and its complementary tail on `EuclideanSpace ℝ ι`.
* `LinearIsometryEquiv.submodulePiLp_orthogonalProjectionOnto`,
  `LinearIsometryEquiv.map_starProjection_apply`, and
  `LinearIsometryEquiv.mem_orthogonal_iff_forall_mem_orthogonal`: coordinatewise orthogonal
  projections and orthogonal complements under a linear isometry equivalence into `PiLp 2 F`.
* `LinearIsometry.cons`: a linear isometry `ψ : 𝕜ⁿ → W` with a unit vector `t` orthogonal to its
  range put first, the linear isometry `𝕜ⁿ⁺¹ → W`, `v ↦ v₀ t + ψ (v₁, …, vₙ)`.
-/

public section

noncomputable section

open scoped BigOperators

namespace EuclideanSpace

variable {𝕜 : Type*} {ι : Type*} [Fintype ι]

/-- The Euclidean norm on `ℝ¹` is the absolute value of the coordinate. -/
theorem norm_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

section take

variable {m n : ℕ}

/-- The first `m` coordinates of a point of `𝕜ⁿ`, for `m ≤ n`: `Fin.take` on Euclidean space. -/
def take (hm : m ≤ n) (x : EuclideanSpace 𝕜 (Fin n)) : EuclideanSpace 𝕜 (Fin m) :=
  WithLp.toLp 2 (Fin.take m hm x.ofLp)

variable [RCLike 𝕜]

theorem continuous_take (hm : m ≤ n) : Continuous (take (𝕜 := 𝕜) hm) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  simp only [Fin.take_apply]
  fun_prop

/-- The zero extension of `w : 𝕜ᵐ` to `𝕜ⁿ` along `Fin.castLE` keeps the first `m` coordinates. -/
theorem piLpExtendByZero_castLEEmb_apply_castLE (hm : m ≤ n) (w : EuclideanSpace 𝕜 (Fin m))
    (i : Fin m) :
    LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb hm) w (Fin.castLE hm i) = w i :=
  (Fin.castLE_injective hm).extend_apply w.ofLp 0 i

/-- Taking the first `m` coordinates undoes the zero extension along `Fin.castLE`. -/
@[simp]
theorem take_piLpExtendByZero_castLEEmb (hm : m ≤ n) (w : EuclideanSpace 𝕜 (Fin m)) :
    take hm (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb hm) w) = w := by
  ext i
  exact piLpExtendByZero_castLEEmb_apply_castLE hm w i

end take

variable [RCLike 𝕜]

section sumEquivProd

/-! `EuclideanSpace.sumEquivProd` is a reducible composite, so `simp` unfolds it through
`ContinuousLinearEquiv.trans_apply` before these lemmas could fire; they are not `@[simp]` and
are meant for `rw` and `simp only`. -/

variable {κ : Type*} [Fintype κ]

end sumEquivProd

section finAddEquivProd

end finAddEquivProd

section sumCompl

variable (𝕜) (p : ι → Prop) [DecidablePred p]

/-- Splitting the coordinates along a predicate `p` identifies `EuclideanSpace 𝕜 ι` with the
product of the Euclidean spaces on the coordinates satisfying `p` and on the others. This is
`EuclideanSpace.sumEquivProd` for the decomposition `ι ≃ {i // p i} ⊕ {i // ¬p i}`. -/
def sumComplEquivProd :
    EuclideanSpace 𝕜 ι ≃L[𝕜] EuclideanSpace 𝕜 {i // p i} × EuclideanSpace 𝕜 {i // ¬p i} :=
  (LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 (Equiv.sumCompl p).symm).toContinuousLinearEquiv.trans
    sumEquivProd

variable {𝕜 p}

@[simp]
theorem sumComplEquivProd_apply_fst (x : EuclideanSpace 𝕜 ι) (i : {i // p i}) :
    (sumComplEquivProd 𝕜 p x).1 i = x i := by
  simp [sumComplEquivProd, Equiv.piCongrLeft']

@[simp]
theorem sumComplEquivProd_apply_snd (x : EuclideanSpace 𝕜 ι) (i : {i // ¬p i}) :
    (sumComplEquivProd 𝕜 p x).2 i = x i := by
  simp [sumComplEquivProd, Equiv.piCongrLeft']

theorem sumComplEquivProd_symm_apply
    (z : EuclideanSpace 𝕜 {i // p i} × EuclideanSpace 𝕜 {i // ¬p i}) (i : ι) :
    (sumComplEquivProd 𝕜 p).symm z i = if h : p i then z.1 ⟨i, h⟩ else z.2 ⟨i, h⟩ := by
  obtain ⟨x, rfl⟩ := (sumComplEquivProd 𝕜 p).surjective z
  split_ifs <;> simp

theorem norm_fst_sumComplEquivProd_sq (x : EuclideanSpace 𝕜 ι) :
    ‖(sumComplEquivProd 𝕜 p x).1‖ ^ 2 = ∑ i with p i, ‖x i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,
    Finset.sum_subtype (F := inferInstance) _ fun _ ↦ Finset.mem_filter_univ _]
  simp

theorem norm_snd_sumComplEquivProd_sq (x : EuclideanSpace 𝕜 ι) :
    ‖(sumComplEquivProd 𝕜 p x).2‖ ^ 2 = ∑ i with ¬p i, ‖x i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,
    Finset.sum_subtype (F := inferInstance) _ fun _ ↦ Finset.mem_filter_univ _]
  simp

/-- The two components of the splitting are orthogonal: their squared norms add up to the squared
norm of the vector. -/
theorem norm_fst_sumComplEquivProd_sq_add_norm_snd_sq (x : EuclideanSpace 𝕜 ι) :
    ‖(sumComplEquivProd 𝕜 p x).1‖ ^ 2 + ‖(sumComplEquivProd 𝕜 p x).2‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_fst_sumComplEquivProd_sq, norm_snd_sumComplEquivProd_sq,
    Finset.sum_filter_add_sum_filter_not, EuclideanSpace.norm_sq_eq]

/-- Scaling the second component of the splitting along `p` by `s` scales the coordinates not
satisfying `p` by `s`. -/
theorem sumComplEquivProd_symm_smul_snd (x : EuclideanSpace 𝕜 ι) (s : 𝕜) :
    (sumComplEquivProd 𝕜 p).symm ((sumComplEquivProd 𝕜 p x).1, s • (sumComplEquivProd 𝕜 p x).2) =
      WithLp.toLp 2 fun i ↦ if p i then x i else s * x i := by
  ext i
  by_cases h : p i <;> simp [sumComplEquivProd_symm_apply, h]

/-- Scaling the second component of the splitting by a factor of norm at most `1` does not
increase the norm. -/
theorem norm_sumComplEquivProd_symm_smul_snd_le (x : EuclideanSpace 𝕜 ι) {s : 𝕜}
    (hs : ‖s‖ ≤ 1) :
    ‖(sumComplEquivProd 𝕜 p).symm
        ((sumComplEquivProd 𝕜 p x).1, s • (sumComplEquivProd 𝕜 p x).2)‖ ≤ ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← norm_fst_sumComplEquivProd_sq_add_norm_snd_sq (p := p),
    ← norm_fst_sumComplEquivProd_sq_add_norm_snd_sq (p := p) x,
    ContinuousLinearEquiv.apply_symm_apply, norm_smul, mul_pow]
  have : ‖s‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hs
  nlinarith [sq_nonneg ‖(sumComplEquivProd 𝕜 p x).2‖]

/-- The second component of the splitting along `p` vanishes exactly when the coordinates not
satisfying `p` do. -/
theorem snd_sumComplEquivProd_eq_zero_iff {x : EuclideanSpace 𝕜 ι} :
    (sumComplEquivProd 𝕜 p x).2 = 0 ↔ ∀ i, ¬p i → x i = 0 := by
  refine ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
  · simpa using congr($h ⟨i, hi⟩)
  · ext i
    simpa using h i i.property

/-- The cell condition `‖u‖² ≤ ε`, `v = 0` on the components `(u, v)` of the splitting along `p`
says that `‖x‖² ≤ ε` and that the coordinates not satisfying `p` vanish. -/
theorem norm_fst_sumComplEquivProd_sq_le_and_snd_eq_zero_iff {x : EuclideanSpace 𝕜 ι} {ε : ℝ} :
    (‖(sumComplEquivProd 𝕜 p x).1‖ ^ 2 ≤ ε ∧ (sumComplEquivProd 𝕜 p x).2 = 0) ↔
      ‖x‖ ^ 2 ≤ ε ∧ ∀ i, ¬p i → x i = 0 := by
  rw [← snd_sumComplEquivProd_eq_zero_iff, ← norm_fst_sumComplEquivProd_sq_add_norm_snd_sq (p := p)]
  refine and_congr_left fun h ↦ ?_
  rw [h, norm_zero]
  simp

/-- The diagonal quadratic form with coefficient `-1` on the coordinates satisfying `p` and `1` on
the others is `-‖u‖² + ‖v‖²` in the components `(u, v)` of the splitting along `p`. -/
theorem sum_ite_neg_one_mul_sq_eq (x : EuclideanSpace ℝ ι) :
    ∑ i, (if p i then -1 else 1) * x i ^ 2 =
      -‖(sumComplEquivProd ℝ p x).1‖ ^ 2 + ‖(sumComplEquivProd ℝ p x).2‖ ^ 2 := by
  simp only [norm_fst_sumComplEquivProd_sq, norm_snd_sumComplEquivProd_sq, Real.norm_eq_abs,
    sq_abs, ite_mul, neg_one_mul, one_mul, Finset.sum_ite, Finset.sum_neg_distrib]

end sumCompl

section finCastLE

variable {m n : ℕ}

end finCastLE

section finsetCompl

open scoped Finset

variable {n k : ℕ}

variable {Z : Finset (Fin n)} {hZ : #Z = k}

end finsetCompl

end EuclideanSpace

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*} [Fintype ι] [Fintype κ]

end TauCeti

namespace LinearEquiv

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

end LinearEquiv

namespace PiLp

open scoped InnerProductSpace

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {F : ι → Type*}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]

section Adjoint

/-! These are stated for a constant family `fun _ ↦ H`: for a dependent family `F`, the coordinate
`F i` is the first implicit argument of `ContinuousLinearMap.adjoint`, and `rw` and `simp` cannot
solve `H =?= ?F ?i` to apply a dependent version to a constant family. -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

end Adjoint

end PiLp

namespace LinearIsometry

variable {ι κ 𝕜 H : Type*} [Fintype ι] [Fintype κ] [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

end LinearIsometry

namespace EuclideanSpace

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

end EuclideanSpace

namespace EuclideanSpace

section Truncation

variable {ι : Type*}

end Truncation

end EuclideanSpace

namespace LinearIsometryEquiv

open scoped InnerProductSpace

variable {ι 𝕜 X : Type*} [Fintype ι] [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]
  (e : X ≃ₗᵢ[𝕜] PiLp 2 F)

end LinearIsometryEquiv

namespace LinearIsometry

open scoped InnerProductSpace

variable {𝕜 W : Type*} [RCLike 𝕜] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] {n : ℕ}
  (ψ : EuclideanSpace 𝕜 (Fin n) →ₗᵢ[𝕜] W) {t : W} (ht : ‖t‖ = 1) (hψ : ∀ v, ⟪t, ψ v⟫_𝕜 = 0)

end LinearIsometry
