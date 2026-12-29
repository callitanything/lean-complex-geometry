/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Sobolev/Wkp/LineDeriv/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Directional derivatives of higher-order Sobolev functions

A function `u ∈ Lᵖ(Ω)` lies in `W^{k+1,p}(Ω)` exactly when, in every direction `v`, it has a weak
derivative `∂_v u` lying in `W^{k,p}(Ω)`; it suffices to check the directions of one orthonormal
basis. This is the description of the Sobolev scale by first derivatives,
`W^{k+1,p}(Ω) = {u ∈ Lᵖ(Ω) : ∂ᵢu ∈ W^{k,p}(Ω) for every i}`, and it is what lets a statement about
`W^{k,p}` be proved by induction on `k` one derivative at a time.

`TauCeti.Wkp` records the derivatives of `u` from the bottom up: the gradient first, and then the
weak Fréchet derivative of the previous field. The fields of `∂_v u` are therefore those of `u`
with `v` substituted in the innermost slot, the one belonging to the gradient. At the first level
this substitution is `A ↦ A† v`, since the gradient is identified with a vector through the inner
product. Conversely, the fields of `u` are reassembled from those of the `∂ᵢu` by inserting
`⟪eᵢ, ·⟫` in the innermost slot. Neither direction uses the symmetry of weak second derivatives,
which is proved separately: since weak derivatives commute, the weak Hessian is symmetric, and weak
directional differentiation commutes with `Wkp.iteratedGradient` at every order, identifying the
top derivative of `Wkp.lineDerivL v (j + 1) u` with evaluation of the outermost slot of
`Wkp.iteratedGradient (j + 1) u` at `v`.

No boundedness or boundary regularity of `Ω` is assumed.

## Main declarations

* `TauCeti.Wkp.exists_hasWeakLineDerivOn_value`: every directional weak derivative of an element
  of `W^{k+1,p}(Ω)` lies in `W^{k,p}(Ω)`.
* `TauCeti.Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq`: the first derivatives
  of an element of `W^{2,p}(Ω)` lie in `W^{1,p}(Ω)`, with gradients given by the weak Hessian.
* `TauCeti.Wkp.lineDerivL`: the directional weak derivative as a bounded operator
  `W^{k+1,p}(Ω) → W^{k,p}(Ω)`, characterised by `TauCeti.Wkp.hasWeakLineDerivOn_lineDerivL`, and
  bundled bilinearly in the direction and function as `TauCeti.Wkp.lineDerivBilinL`.
* `TauCeti.Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn`: if the weak derivatives of
  `u ∈ Lᵖ(Ω)` along an orthonormal basis lie in `W^{k,p}(Ω)`, then `u ∈ W^{k+1,p}(Ω)`.
* `TauCeti.Wkp.exists_value_eq_and_lineDerivL_eq_of_forall_hasWeakLineDerivOn`: the same with
  given derivatives `d i ∈ W^{k,p}(Ω)`, identifying `Wkp.lineDerivL (b i) k` of the result as `d i`.
* `TauCeti.Wkp.exists_value_eq_iff_forall_exists_hasWeakLineDerivOn`: the two combined.
* `TauCeti.Wkp.exists_value_ae_eq_of_forall_hasWeakLineDerivOn`: the reverse direction for a
  function representative, with weak derivatives in every direction.
* `TauCeti.W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn`: the second-order case in the
  form a difference-quotient argument supplies, with `Lᵖ` weak derivatives of the components
  `⟪∇u, eⱼ⟫` of the weak gradient.
* `TauCeti.W1p.exists_lowerOrder_eq_of_gradient_eq_of_hasWeakLineDerivOn`: the same on an open
  subdomain `V ≤ Ω`, for any `u ∈ W^{1,p}(V)` whose weak gradient agrees on `V` with that of a
  function on `Ω` whose gradient components are weakly differentiable.
* `TauCeti.W1p.exists_lowerOrder_eq_and_iteratedGradient_ae_eq_of_forall_hasWeakLineDerivOn`: if
  `u ∈ W^{1,p}(Ω)` has weak derivatives in `W^{1,p}(Ω)` along an orthonormal basis, then it is the
  first-order part of an element of `W^{2,p}(Ω)` whose weak Hessian along the basis is given by
  their gradients.
* `TauCeti.Wkp.norm_iteratedGradient_one_le_sum`: the `Lᵖ` norm of the weak Hessian is at most
  the sum of the `Lᵖ` norms of the derivatives `∂ᵢ ⟪∇u, eⱼ⟫`.
* `TauCeti.W1p.exists_lowerOrder_eq_restrictL_and_norm_iteratedGradient_one_le`: second weak
  derivatives on `V ≤ Ω` in every pair of directions, bounded by `‖y‖ ‖w‖ X`, put the restriction
  of `u` to `V` in `W^{2,p}(V)`, with weak Hessian of norm at most `n² X`.
* `TauCeti.Wkp.inner_iteratedGradient_one_apply_ae_eq`: the weak Hessian is symmetric.
* `TauCeti.Wkp.inner_setAverage_iteratedGradient_one_apply_comm`: so is its average over any
  subset of `Ω`.
* `TauCeti.Wkp.adjoint_iteratedGradient_one_ae_eq`: the weak Hessian is self-adjoint almost
  everywhere.
* `TauCeti.Wkp.lineDerivL_comm`: bundled directional derivatives commute at every Sobolev order.
* `TauCeti.Wkp.hasWeakLineDerivOn_inner_iteratedGradient_one_comm`: weak derivatives of the
  entries of the weak Hessian commute with its slots.
* `TauCeti.Wkp.exists_hasWeakLineDerivOn_inner_iteratedGradient_one_of_normal_of_tangential`: the
  third weak derivatives of an element of `W^{2,p}(Ω)` lie in `Lᵖ(Ω)` once those with a direction
  orthogonal to `ν` and the purely normal one `∂_ν ∂_ν ∂_ν u` do.
* `TauCeti.Wkp.hasWeakLineDerivOn_iteratedGradient`: weak directional differentiation commutes
  with `Wkp.iteratedGradient`.
* `TauCeti.Wkp.toOrderL_lineDerivL`: commutation of `lineDerivL` with order truncation
  `Wkp.toOrderL`.
* `TauCeti.Wkp.iteratedGradient_lineDerivL` and `TauCeti.Wkp.iteratedGradient_lineDerivL_ae`:
  the top weak derivative of `Wkp.lineDerivL v (j + 1) u` evaluates the outermost slot of
  `Wkp.iteratedGradient (j + 1) u` at `v`.
* `TauCeti.Wkp.iteratedGradient_lineDerivL_eq_zero_of_eq_zero`: vanishing of the top weak
  derivative is inherited by every directional derivative `Wkp.lineDerivL v (j + 1) u`.
* `TauCeti.Wkp.norm_lineDerivL_zero_apply_le`, `TauCeti.Wkp.norm_iteratedGradient_lineDerivL_le`,
  `TauCeti.Wkp.norm_lineDerivL_le_of_exponent_two`, `TauCeti.Wkp.norm_lineDerivL_le`, and
  `TauCeti.Wkp.norm_lineDerivBilinL_le`: sharp componentwise (`1`) and Sobolev graph-norm (`1` at
  `k = 0` or `p = 2`, `√2` in general) bounds for `lineDerivL` and `lineDerivBilinL`.
* `TauCeti.Wkp.value_lineDerivL_lineDerivL_ae_eq` and
  `TauCeti.Wkp.ae_inner_gradient_firstOrder_lineDerivL_eq`: every second derivative of `U` from
  the purely normal one `∂_e ∂_e U` and the derivatives of the tangential derivatives of `U`.

## References

* L. C. Evans, *Partial Differential Equations*, §5.2.2.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Substituting and inserting a direction in the innermost slot -/

/-- Substitute `v` in the innermost slot of an iterated gradient. At order one this is
`A ↦ A† v`, the vector `w` with `⟪w, h⟫ = ⟪v, A h⟫`; at higher orders it acts on the value of
the outer slots. -/
private def contractL (v : E) : (j : ℕ) → IteratedGradient E (j + 1) →L[ℝ] IteratedGradient E j
  | 0 => LinearMap.toContinuousLinearMap
      { toFun := fun A : E →L[ℝ] E => ContinuousLinearMap.adjoint A v
        map_add' := fun A B => by simp
        map_smul' := fun c A => by simp }
  | j + 1 => ContinuousLinearMap.compL ℝ E _ _ (contractL v j)

/-- Insert the functional `⟪w, ·⟫` with value `e` in the innermost slot of an iterated gradient:
at order zero `w ↦ (h ↦ ⟪w, h⟫ e)`, and at higher orders the same on the value of the outer
slots. -/
private def insertL (e : E) : (j : ℕ) → IteratedGradient E j →L[ℝ] IteratedGradient E (j + 1)
  | 0 => LinearMap.toContinuousLinearMap
      { toFun := fun w : E => (innerSL ℝ w).smulRight e
        map_add' := fun w w' => by ext; simp [add_smul]
        map_smul' := fun c w => by ext; simp [smul_smul] }
  | j + 1 => ContinuousLinearMap.compL ℝ E _ _ (insertL e j)

private theorem inner_contractL_zero (v : E) (A : E →L[ℝ] E) (h : E) :
    ⟪contractL v 0 A, h⟫_ℝ = ⟪v, A h⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left A h v

private theorem insertL_zero_apply (e w h : E) : insertL e 0 w h = ⟪w, h⟫_ℝ • e :=
  (rfl)

private theorem contractL_succ_apply (v : E) (j : ℕ) (A : IteratedGradient E (j + 2)) :
    contractL v (j + 1) A = (contractL v j).comp A :=
  (rfl)

private theorem insertL_succ_apply (e : E) (j : ℕ) (A : IteratedGradient E (j + 1)) :
    insertL e (j + 1) A = (insertL e j).comp A :=
  (rfl)

variable [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-! ### From `W^{k+1,p}` to the directional derivatives -/

/-- The first-order case of `TauCeti.Wkp.exists_wkp_lineDeriv`: a directional derivative of an
element of `W^{2,p}(Ω)` lies in `W^{1,p}(Ω)`, with gradient obtained by substituting the
direction in the innermost slot of the Hessian field. -/
private theorem Wkp.exists_wkp_lineDeriv_zero (v : E) (w : Wkp mu Omega p 2) :
    ∃ d : Wkp mu Omega p 1, HasWeakLineDerivOn mu Omega (Wkp.value 2 w) (Wkp.value 1 d) v ∧
      Wkp.iteratedGradient 0 d = (contractL v 0).compLp (Wkp.iteratedGradient 1 w) := by
  set w₁ := Wkp.lowerOrder 1 w
  have hH := Wkp.hasWeakFDerivOn_iteratedGradient 0 w
  -- the candidate value `⟪v, ∇u⟫` and its weak gradient `(D²u)† v`
  have hd : HasWeakFDerivOn mu Omega ((innerSL ℝ v).compLp (Wkp.iteratedGradient 0 w₁))
      (fun x => innerSL ℝ ((contractL v 0).compLp (Wkp.iteratedGradient 1 w) x)) := by
    refine ((hH.clm_comp (innerSL ℝ v)).congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [(innerSL ℝ v).coeFn_compLp (Wkp.iteratedGradient 0 w₁)] with x hx
      rw [hx]
    · filter_upwards [(contractL v 0).coeFn_compLp (Wkp.iteratedGradient 1 w)] with x hx
      ext h
      rw [hx, innerSL_apply_apply, inner_contractL_zero, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply]
  refine ⟨W1p.mk _ _ hd, ?_, (Wkp.iteratedGradient_zero _).trans (W1p.gradient_mk _ _ hd)⟩
  rw [Wkp.value_one (W1p.mk _ _ hd), W1p.value_mk, Wkp.value_succ]
  have hu := (Wkp.hasWeakFDerivOn_value w₁).hasWeakLineDerivOn v
  refine hu.congr_ae_deriv ?_
  filter_upwards [(innerSL ℝ v).coeFn_compLp (Wkp.iteratedGradient 0 w₁)] with x hx
  rw [hx, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]

/-- A directional derivative of an element of `W^{k+2,p}(Ω)` lies in `W^{k+1,p}(Ω)`, and its
highest derivative is obtained by substituting the direction in the innermost slot of the
highest derivative of the original function. -/
private theorem Wkp.exists_wkp_lineDeriv (v : E) :
    ∀ (k : ℕ) (w : Wkp mu Omega p (k + 2)), ∃ d : Wkp mu Omega p (k + 1),
      HasWeakLineDerivOn mu Omega (Wkp.value (k + 2) w) (Wkp.value (k + 1) d) v ∧
        Wkp.iteratedGradient k d = (contractL v k).compLp (Wkp.iteratedGradient (k + 1) w)
  | 0, w => Wkp.exists_wkp_lineDeriv_zero v w
  | k + 1, w => by
      obtain ⟨d, hd, hdk⟩ := Wkp.exists_wkp_lineDeriv v k (Wkp.lowerOrder (k + 2) w)
      have hD : HasWeakFDerivOn mu Omega (Wkp.iteratedGradient k d)
          ((contractL v (k + 1)).compLp (Wkp.iteratedGradient (k + 2) w)) := by
        rw [hdk]
        refine (((Wkp.hasWeakFDerivOn_iteratedGradient (k + 1) w).clm_comp
          (contractL v k)).congr_ae ?_).congr_ae_deriv ?_
        · exact Filter.EventuallyEq.symm ((contractL v k).coeFn_compLp _)
        · filter_upwards [(contractL v (k + 1)).coeFn_compLp (Wkp.iteratedGradient (k + 2) w)]
            with x hx
          rw [hx, contractL_succ_apply]
      refine ⟨Wkp.mk k d _ hD, ?_, Wkp.iteratedGradient_mk k d _ hD⟩
      rw [Wkp.value_mk, Wkp.value_succ (k + 2) w]
      exact hd

/-- The first-order case of `TauCeti.Wkp.exists_hasWeakLineDerivOn_value`: the derivative of an
element of `W^{1,p}(Ω)` in the direction `v` is the component `⟪v, ∇u⟫` of its weak gradient. -/
theorem Wkp.hasWeakLineDerivOn_value_innerSL_compLp (v : E) (w : Wkp mu Omega p 1) :
    HasWeakLineDerivOn mu Omega (Wkp.value 1 w)
      (Wkp.value 0 ((innerSL ℝ v).compLp (Wkp.iteratedGradient 0 w))) v := by
  rw [Wkp.value_zero]
  refine ((Wkp.hasWeakFDerivOn_value w).hasWeakLineDerivOn v).congr_ae_deriv ?_
  filter_upwards [(innerSL ℝ v).coeFn_compLp (Wkp.iteratedGradient 0 w)] with x hx
  rw [hx, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]

/-- **Directional derivatives of Sobolev functions are Sobolev.** In every direction `v`, an
element of `W^{k+1,p}(Ω)` has a weak derivative which is the value of an element of
`W^{k,p}(Ω)`. -/
theorem Wkp.exists_hasWeakLineDerivOn_value :
    ∀ (k : ℕ) (w : Wkp mu Omega p (k + 1)) (v : E), ∃ d : Wkp mu Omega p k,
      HasWeakLineDerivOn mu Omega (Wkp.value (k + 1) w) (Wkp.value k d) v
  | 0, w, v => ⟨_, Wkp.hasWeakLineDerivOn_value_innerSL_compLp v w⟩
  | k + 1, w, v => (Wkp.exists_wkp_lineDeriv v k w).imp fun _ h => h.1

/-! ### The directional derivative as a bounded operator -/

/-- An element of `W^{k,p}(Ω)` is determined by being a weak derivative of a given function in a
given direction. -/
theorem Wkp.eq_of_hasWeakLineDerivOn {k : ℕ} {u : E → ℝ} {v : E} {d d' : Wkp mu Omega p k}
    (h : HasWeakLineDerivOn mu Omega u (Wkp.value k d) v)
    (h' : HasWeakLineDerivOn mu Omega u (Wkp.value k d') v) : d = d' :=
  Wkp.ext k (Lp.ext (h.ae_eq h'))

/-- The directional derivative `W^{k+1,p}(Ω) → W^{k,p}(Ω)` is bounded: its graph norm is
controlled by the graph norm of the function, one order higher. -/
private theorem Wkp.exists_norm_le_of_hasWeakLineDerivOn (v : E) :
    ∀ k : ℕ, ∃ C : ℝ≥0, ∀ (w : Wkp mu Omega p (k + 1)) (d : Wkp mu Omega p k),
      HasWeakLineDerivOn mu Omega (Wkp.value (k + 1) w) (Wkp.value k d) v → ‖d‖ ≤ C * ‖w‖
  | 0 => by
    refine ⟨‖innerSL ℝ v‖₊, fun w d h => ?_⟩
    rw [Wkp.eq_of_hasWeakLineDerivOn h (Wkp.hasWeakLineDerivOn_value_innerSL_compLp v w),
      coe_nnNorm]
    exact ((innerSL ℝ v).norm_compLp_le _).trans
      (mul_le_mul_of_nonneg_left (Wkp.norm_iteratedGradient_le 0 w) (norm_nonneg _))
  | k + 1 => by
    obtain ⟨C, hC⟩ := Wkp.exists_norm_le_of_hasWeakLineDerivOn v k
    refine ⟨C + ‖contractL v k‖₊, fun w d h => ?_⟩
    obtain ⟨d', hd', hdk⟩ := Wkp.exists_wkp_lineDeriv v k w
    obtain rfl := Wkp.eq_of_hasWeakLineDerivOn h hd'
    rw [Wkp.value_succ (k + 1) w, Wkp.value_succ k d] at h
    have hlow := (hC _ _ h).trans
      (mul_le_mul_of_nonneg_left (Wkp.norm_lowerOrder_le (k + 1) w) C.coe_nonneg)
    have htop : ‖Wkp.iteratedGradient k d‖ ≤ ‖contractL v k‖ * ‖w‖ := by
      rw [hdk]
      exact ((contractL v k).norm_compLp_le _).trans
        (mul_le_mul_of_nonneg_left (Wkp.norm_iteratedGradient_le (k + 1) w) (norm_nonneg _))
    calc ‖d‖ ≤ ‖Wkp.lowerOrder k d‖ + ‖Wkp.iteratedGradient k d‖ :=
          Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient k d
      _ ≤ C * ‖w‖ + ‖contractL v k‖ * ‖w‖ := add_le_add hlow htop
      _ = ↑(C + ‖contractL v k‖₊) * ‖w‖ := by push_cast; ring

/-- **The directional derivative as a bounded operator.** The weak derivative in the direction
`v`, as a continuous linear map `W^{k+1,p}(Ω) → W^{k,p}(Ω)`; it is characterised by
`TauCeti.Wkp.hasWeakLineDerivOn_lineDerivL`. -/
def Wkp.lineDerivL (v : E) (k : ℕ) : Wkp mu Omega p (k + 1) →L[ℝ] Wkp mu Omega p k :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun w => (Wkp.exists_hasWeakLineDerivOn_value k w v).choose
      map_add' := fun w w' => by
        refine Wkp.eq_of_hasWeakLineDerivOn
          (Wkp.exists_hasWeakLineDerivOn_value k (w + w') v).choose_spec ?_
        refine (((Wkp.exists_hasWeakLineDerivOn_value k w v).choose_spec.add
          (Wkp.exists_hasWeakLineDerivOn_value k w' v).choose_spec).congr_ae ?_).congr_ae_deriv ?_
        · rw [Wkp.value_add]
          exact (Lp.coeFn_add _ _).symm
        · rw [Wkp.value_add]
          exact (Lp.coeFn_add _ _).symm
      map_smul' := fun c w => by
        refine Wkp.eq_of_hasWeakLineDerivOn
          (Wkp.exists_hasWeakLineDerivOn_value k (c • w) v).choose_spec ?_
        refine (((Wkp.exists_hasWeakLineDerivOn_value k w v).choose_spec.const_smul
          c).congr_ae ?_).congr_ae_deriv ?_
        · rw [Wkp.value_smul]
          exact (Lp.coeFn_smul _ _).symm
        · rw [RingHom.id_apply, Wkp.value_smul]
          exact (Lp.coeFn_smul _ _).symm }
    (by
      obtain ⟨C, hC⟩ := Wkp.exists_norm_le_of_hasWeakLineDerivOn (mu := mu) (Omega := Omega)
        (p := p) v k
      exact ⟨C, fun w => hC w _ (Wkp.exists_hasWeakLineDerivOn_value k w v).choose_spec⟩)

/-- The value of `TauCeti.Wkp.lineDerivL v k w` is a weak derivative of the value of `w` in the
direction `v`. -/
theorem Wkp.hasWeakLineDerivOn_lineDerivL (v : E) (k : ℕ) (w : Wkp mu Omega p (k + 1)) :
    HasWeakLineDerivOn mu Omega (Wkp.value (k + 1) w) (Wkp.value k (Wkp.lineDerivL v k w)) v :=
  (Wkp.exists_hasWeakLineDerivOn_value k w v).choose_spec

/-! ### From the directional derivatives to `W^{k+1,p}` -/

section Assembly

variable {ι : Type*} [Fintype ι]

/-- The first-order case of `TauCeti.Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn`: weak
derivatives in `Lᵖ(Ω)` along an orthonormal basis assemble into a weak gradient. -/
private theorem W1p.exists_value_eq_gradient_eq (b : OrthonormalBasis ι ℝ E)
    (u : Lp ℝ p (mu.restrict Omega)) (d : ι → Lp ℝ p (mu.restrict Omega))
    (hd : ∀ i, HasWeakLineDerivOn mu Omega u (d i) (b i)) :
    ∃ w : W1p mu Omega p, W1p.value w = u ∧
      W1p.gradient w = ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (b i)).compLp (d i) := by
  classical
  set g := ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (b i)).compLp (d i)
  have hg : ∀ k, (fun x => innerSL ℝ (g x) (b k)) =ᵐ[mu.restrict Omega] d k := by
    intro k
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun i => (ContinuousLinearMap.toSpanSingleton ℝ (b i)).compLp (d i),
      ae_all_iff.mpr fun i => (ContinuousLinearMap.toSpanSingleton ℝ (b i)).coeFn_compLp (d i)]
      with x hsum hcomp
    rw [hsum, innerSL_apply_apply, sum_inner]
    simp [hcomp, inner_smul_left, OrthonormalBasis.inner_eq_ite]
  have hu : LocallyIntegrableOn (u : E → ℝ) Omega mu :=
    Lp.locallyIntegrableOn u Fact.out
  have hw : HasWeakFDerivOn mu Omega u (fun x => innerSL ℝ (g x)) :=
    b.toBasis.hasWeakFDerivOn_of_forall hu fun k => by
      simpa only [OrthonormalBasis.coe_toBasis] using (hd k).congr_ae_deriv (hg k).symm
  exact ⟨W1p.mk u g hw, W1p.value_mk u g hw, W1p.gradient_mk u g hw⟩

/-- The second-order case of `TauCeti.Wkp.exists_wkp_succ_of_forall`. -/
private theorem Wkp.exists_wkp_two_of_forall (b : OrthonormalBasis ι ℝ E)
    (u : Lp ℝ p (mu.restrict Omega)) (d : ι → Wkp mu Omega p 1)
    (hd : ∀ i, HasWeakLineDerivOn mu Omega u (Wkp.value 1 (d i)) (b i)) :
    ∃ w : Wkp mu Omega p 2, Wkp.value 2 w = u ∧ Wkp.iteratedGradient 1 w =
      ∑ i, (insertL (b i) 0).compLp (Wkp.iteratedGradient 0 (d i)) := by
  obtain ⟨w₁, hw₁, hg₁⟩ := W1p.exists_value_eq_gradient_eq b u _ hd
  set D := ∑ i, (insertL (b i) 0).compLp (Wkp.iteratedGradient 0 (d i))
  -- `∇u = ∑ᵢ (∂ᵢu) eᵢ`, and each summand has weak derivative `h ↦ ⟪∇∂ᵢu, h⟫ eᵢ`
  have hD : HasWeakFDerivOn mu Omega (Wkp.iteratedGradient 0 w₁) D := by
    have hsum := HasWeakFDerivOn.sum Finset.univ fun i _ =>
      (Wkp.hasWeakFDerivOn_value (d i)).clm_comp (ContinuousLinearMap.toSpanSingleton ℝ (b i))
    rw [Wkp.iteratedGradient_zero w₁, hg₁]
    refine (hsum.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        fun i => (ContinuousLinearMap.toSpanSingleton ℝ (b i)).compLp (Wkp.value 1 (d i)),
        ae_all_iff.mpr fun i =>
          (ContinuousLinearMap.toSpanSingleton ℝ (b i)).coeFn_compLp (Wkp.value 1 (d i))]
        with x hsum hcomp
      simp only [hsum, hcomp]
    · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        fun i => (insertL (b i) 0).compLp (Wkp.iteratedGradient 0 (d i)),
        ae_all_iff.mpr fun i => (insertL (b i) 0).coeFn_compLp (Wkp.iteratedGradient 0 (d i))]
        with x hsum hcomp
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum.symm
      ext h
      rw [hcomp i, insertL_zero_apply]
      simp
  refine ⟨Wkp.mk 0 w₁ D hD, ?_, Wkp.iteratedGradient_mk 0 w₁ D hD⟩
  rw [Wkp.value_mk 0 w₁ D hD, Wkp.value_one w₁, hw₁]

/-- Elements of `W^{k+1,p}(Ω)` that are weak derivatives of `u` along an orthonormal basis assemble
into an element of `W^{k+2,p}(Ω)` with value `u`, whose highest derivative is obtained by
inserting the basis functionals in the innermost slot. -/
private theorem Wkp.exists_wkp_succ_of_forall (b : OrthonormalBasis ι ℝ E)
    (u : Lp ℝ p (mu.restrict Omega)) :
    ∀ (k : ℕ) (d : ι → Wkp mu Omega p (k + 1)),
      (∀ i, HasWeakLineDerivOn mu Omega u (Wkp.value (k + 1) (d i)) (b i)) →
      ∃ w : Wkp mu Omega p (k + 2), Wkp.value (k + 2) w = u ∧ Wkp.iteratedGradient (k + 1) w =
        ∑ i, (insertL (b i) k).compLp (Wkp.iteratedGradient k (d i))
  | 0, d, hd => Wkp.exists_wkp_two_of_forall b u d hd
  | k + 1, d, hd => by
      obtain ⟨w, hw, hwk⟩ := Wkp.exists_wkp_succ_of_forall b u k
        (fun i => Wkp.lowerOrder (k + 1) (d i)) fun i => by
          simpa only [← Wkp.value_succ] using hd i
      set D := ∑ i, (insertL (b i) (k + 1)).compLp (Wkp.iteratedGradient (k + 1) (d i))
      have hD : HasWeakFDerivOn mu Omega (Wkp.iteratedGradient (k + 1) w) D := by
        have hsum := HasWeakFDerivOn.sum Finset.univ fun i _ =>
          (Wkp.hasWeakFDerivOn_iteratedGradient k (d i)).clm_comp (insertL (b i) k)
        rw [hwk]
        refine (hsum.congr_ae ?_).congr_ae_deriv ?_
        · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun i => (insertL (b i) k).compLp
            (Wkp.iteratedGradient k (Wkp.lowerOrder (k + 1) (d i))),
            ae_all_iff.mpr fun i => (insertL (b i) k).coeFn_compLp
              (Wkp.iteratedGradient k (Wkp.lowerOrder (k + 1) (d i)))]
            with x hsum hcomp
          simp only [hsum, hcomp]
        · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun i =>
            (insertL (b i) (k + 1)).compLp (Wkp.iteratedGradient (k + 1) (d i)),
            ae_all_iff.mpr fun i => (insertL (b i) (k + 1)).coeFn_compLp
              (Wkp.iteratedGradient (k + 1) (d i))]
            with x hsum hcomp
          rw [hsum]
          exact Finset.sum_congr rfl fun i _ => by rw [hcomp i, insertL_succ_apply]
      refine ⟨Wkp.mk (k + 1) w D hD, ?_, Wkp.iteratedGradient_mk (k + 1) w D hD⟩
      rw [Wkp.value_mk, hw]

/-- **Sobolev functions from their directional derivatives.** If, along every vector of an
orthonormal basis, `u ∈ Lᵖ(Ω)` has a weak derivative which is the value of an element of
`W^{k,p}(Ω)`, then `u` is the value of an element of `W^{k+1,p}(Ω)`. -/
theorem Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn (b : OrthonormalBasis ι ℝ E)
    (u : Lp ℝ p (mu.restrict Omega)) :
    ∀ k : ℕ, (∀ i, ∃ d : Wkp mu Omega p k,
      HasWeakLineDerivOn mu Omega u (Wkp.value k d) (b i)) →
      ∃ w : Wkp mu Omega p (k + 1), Wkp.value (k + 1) w = u
  | 0, h => by
      choose d hd using h
      obtain ⟨w, hw, -⟩ := W1p.exists_value_eq_gradient_eq b u d fun i => by
        simpa only [Wkp.value_zero] using hd i
      exact ⟨w, (Wkp.value_one w).trans hw⟩
  | k + 1, h => by
      choose d hd using h
      obtain ⟨w, hw, -⟩ := Wkp.exists_wkp_succ_of_forall b u k d hd
      exact ⟨w, hw⟩

end Assembly

/-- **The Sobolev scale by first derivatives.** A function `u ∈ Lᵖ(Ω)` is the value of an element
of `W^{k+1,p}(Ω)` exactly when, in every direction, it has a weak derivative which is the value of
an element of `W^{k,p}(Ω)`. -/
theorem Wkp.exists_value_eq_iff_forall_exists_hasWeakLineDerivOn (k : ℕ)
    (u : Lp ℝ p (mu.restrict Omega)) :
    (∃ w : Wkp mu Omega p (k + 1), Wkp.value (k + 1) w = u) ↔
      ∀ v : E, ∃ d : Wkp mu Omega p k, HasWeakLineDerivOn mu Omega u (Wkp.value k d) v := by
  refine ⟨fun ⟨w, hw⟩ v => hw ▸ Wkp.exists_hasWeakLineDerivOn_value k w v, fun h => ?_⟩
  exact Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn (stdOrthonormalBasis ℝ E) u k
    fun i => h _

/-- A function `w` in `Lᵖ(Ω)` whose weak derivative on `Ω` in every direction `v` is the value of
an element `d v` of `W^{k,p}(Ω)` agrees almost everywhere on `Ω` with the value of an element of
`W^{k+1,p}(Ω)`. This is `TauCeti.Wkp.exists_value_eq_iff_forall_exists_hasWeakLineDerivOn` for a
function representative rather than an element of `Lᵖ`. -/
theorem Wkp.exists_value_ae_eq_of_forall_hasWeakLineDerivOn (k : ℕ) {w : E → ℝ}
    (hw : MemLp w p (mu.restrict Omega)) (d : E → Wkp mu Omega p k)
    (hd : ∀ v, HasWeakLineDerivOn mu Omega w (Wkp.value k (d v)) v) :
    ∃ W : Wkp mu Omega p (k + 1), Wkp.value (k + 1) W =ᵐ[mu.restrict Omega] w := by
  obtain ⟨W, hW⟩ := (Wkp.exists_value_eq_iff_forall_exists_hasWeakLineDerivOn k
    (hw.toLp w)).2 fun v => ⟨d v, (hd v).congr_ae hw.coeFn_toLp.symm⟩
  exact ⟨W, hW ▸ hw.coeFn_toLp⟩

/-! ### Second order from the components of the gradient -/

/-! ### Commutativity of directional derivatives -/

/-! ### Commutativity of directional derivatives with `iteratedGradient` -/

/-! ### Symmetry of the weak Hessian -/

/-! ### Componentwise and graph-norm bounds -/

/-! ### Second derivatives from the normal and the tangential ones -/

end TauCeti
