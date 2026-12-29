/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Sobolev/Wkp/InfinityMultiplication.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.Convex
import TauCeti.MeasureTheory.Function.Lp.Norm
public import TauCeti.Analysis.Sobolev.Wkp.Classical
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Analysis.Calculus.IteratedGradient.Multilinear

/-!
# Multiplication in `W^{k,∞}(Ω)`

For every open set `Ω` of a finite-dimensional real inner product space and every order `k`, the
Sobolev space `W^{k,∞}(Ω)` is closed under pointwise multiplication, and multiplication is a
bounded bilinear map `W^{k,∞}(Ω) × W^{k,∞}(Ω) → W^{k,∞}(Ω)`
(`TauCeti.Wkp.mulTopL`). This is the endpoint `p = ∞` of the algebra property of `W^{k,p}` for
`k > n / p`: at `p = ∞` the condition holds at every order, including `k = 0`, where the space is
`L^∞(Ω)`. Neither boundedness nor boundary regularity of `Ω` is assumed.

More generally, multiplication by an element of `W^{k,∞}(Ω)` preserves `W^{k,p}(Ω)` for every
`1 ≤ p ≤ ∞` (`TauCeti.Wkp.exists_value_ae_eq_mul_top`). This is how coefficients with `k` bounded
weak derivatives act on Sobolev functions of order `k`, as the lower-order coefficients of an
elliptic equation do in the interior regularity bootstrap.

A positive-order element of `W^{k,∞}(Ω)` has a representative that is locally Lipschitz on `Ω`,
the precise representative of its first-order part
(`TauCeti.W1p.locallyLipschitzOn_preciseRepresentative`), whose classical directional derivatives
are almost everywhere its weak ones (`TauCeti.W1p.lineDeriv_preciseRepresentative_ae_eq`). The
Leibniz rule with a locally Lipschitz factor (`TauCeti.HasWeakLineDerivOn.locallyLipschitzOn_smul`)
then gives the weak Leibniz rule `∂ᵥ(u w) = (∂ᵥu) w + u (∂ᵥw)`
(`TauCeti.Wkp.hasWeakLineDerivOn_value_mul_top`), where the other factor `u` may lie in any
`W^{k+1,p}(Ω)`. Higher orders follow by induction, describing `W^{k+1,p}` by first derivatives
(`TauCeti.Wkp.exists_value_ae_eq_of_forall_hasWeakLineDerivOn`): both terms of the Leibniz rule
are products of an element of `W^{k,p}` and an element of `W^{k,∞}`. The factor in `W^{k,∞}` is
bounded, so Hölder's inequality with the exponents `p` and `∞` keeps every product in `Lᵖ`, and no
interpolation inequality is needed. Boundedness of the bilinear map comes from the
closed graph theorem, through the shared construction `TauCeti.Wkp.bilinOfAeMul`.

The closed graph theorem gives no control of the constant. The same induction does: in dimension
`n`, the Sobolev seminorms of the product satisfy the **Leibniz estimate**

`|u w|_{j,p} ≤ n ^ j ∑_{i ≤ j} (j choose i) |w|_{i,∞} |u|_{j-i,p}`

(`TauCeti.Wkp.seminorm_le_pow_mul_sum_choose_mul_of_value_ae_eq_mul`), with a constant independent
of `Ω` and every term of total order `j`. This is the form in which a coefficient with bounded
derivatives multiplies a Sobolev function in estimates that must be invariant under dilations, such
as interior regularity estimates on balls whose constants depend only on dimensionless combinations
of the coefficient bounds and the radius.

The same induction controls division by a factor bounded below: if `w ≥ λ > 0` and `z = v w`, then
the seminorms of `v` are bounded by those of `z` divided by `λ`, with a constant depending only on
the dimension, the order and a bound for `|w|_{i,∞} / λ`
(`TauCeti.Wkp.exists_forall_seminorm_le_of_value_ae_eq_mul_of_le`). Each derivative `∂ᵢv` is the
quotient of `∂ᵢz - v ∂ᵢw` by `w`, one order lower.

## Main declarations

* `TauCeti.Wkp.hasWeakLineDerivOn_value_mul_top`: the weak Leibniz rule for the product of a
  positive-order element of `W^{k,p}(Ω)` and one of `W^{k,∞}(Ω)`, possibly of different orders.
* `TauCeti.Wkp.exists_value_ae_eq_mul_top`: the product of an element of `W^{k,p}(Ω)` and one of
  `W^{k,∞}(Ω)` lies in `W^{k,p}(Ω)`; for `p = ∞`, `W^{k,∞}(Ω)` is closed under multiplication.
* `TauCeti.Wkp.seminorm_le_pow_mul_sum_choose_mul_of_value_ae_eq_mul`: the Leibniz estimate for
  the seminorms of such a product, and `TauCeti.Wkp.seminorm_le_of_value_ae_eq_mul`, its form for
  constant bounds.
* `TauCeti.Wkp.exists_forall_seminorm_le_of_value_ae_eq_mul_of_le`: the seminorm estimate for
  division by a factor bounded below.
* `TauCeti.Wkp.mulTopL`: multiplication on `W^{k,∞}(Ω)` as a bounded bilinear map, characterized
  by `TauCeti.Wkp.value_mulTopL_ae` and `TauCeti.Wkp.eq_mulTopL_iff`.
* `TauCeti.Wkp.mulTopL_comm`, `TauCeti.Wkp.mulTopL_assoc`: the product is commutative and
  associative.
* `TauCeti.Wkp.lowerOrder_mulTopL`: it commutes with forgetting the highest derivative.
* `TauCeti.Wkp.lineDerivL_mulTopL`: the Leibniz rule for the bundled product.

## References

* R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Theorem 4.39.
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed.,
  §4.2.3 (Lipschitz functions and `W^{1,∞}`).

The induction on the order is adapted from Tau Ceti contribution
[#1135](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/1135),
*multiplication in `W^{k,p}(ℝⁿ)` for `p > n` at every order*.
-/

public section

noncomputable section

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology InnerProductSpace

namespace TauCeti

namespace Wkp

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The weak Leibniz rule -/

/-- **The weak Leibniz rule with a factor in `W^{k,∞}(Ω)`.** The product of `u ∈ W^{i+1,p}(Ω)`
and `w ∈ W^{m+1,∞}(Ω)` has, in every direction `v`, the weak derivative `(∂ᵥu) w + u (∂ᵥw)`. -/
theorem hasWeakLineDerivOn_value_mul_top {i m : ℕ} (u : Wkp mu Omega p (i + 1))
    (w : Wkp mu Omega ∞ (m + 1)) (v : E) :
    HasWeakLineDerivOn mu Omega (fun x => value (i + 1) u x * value (m + 1) w x)
      (fun x => value i (lineDerivL v i u) x * value (m + 1) w x +
        value (i + 1) u x * value m (lineDerivL v m w) x) v := by
  -- The precise representative `ψ` of `w` is locally Lipschitz, equal to `w` almost everywhere,
  -- and its classical directional derivative is almost everywhere `∂ᵥw`.
  have hll := W1p.locallyLipschitzOn_preciseRepresentative (firstOrder m w)
  have hψ := W1p.ae_eq_preciseRepresentative (firstOrder m w)
  have hdψ := W1p.lineDeriv_preciseRepresentative_ae_eq (firstOrder m w) v
  have hgrad := ((W1p.hasWeakFDerivOn (firstOrder m w)).hasWeakLineDerivOn v).ae_eq
    (by simpa only [value_firstOrder] using hasWeakLineDerivOn_lineDerivL v m w)
  rw [value_firstOrder] at hll hψ hdψ
  refine (((hasWeakLineDerivOn_lineDerivL v i u).locallyLipschitzOn_smul hll).congr_ae
    ?_).congr_ae_deriv ?_
  · filter_upwards [hψ] with x hx
    rw [smul_eq_mul, ← hx, mul_comm]
  · filter_upwards [hψ, hdψ, hgrad] with x hx hdx hgx
    rw [smul_eq_mul, smul_eq_mul, ← hx, hdx, ← innerSL_apply_apply ℝ, hgx]
    ring

/-- The weak Leibniz rule with the two products on the right represented by elements `z₁` and
`z₂` of `W^{k,p}(Ω)`. -/
private theorem hasWeakLineDerivOn_value_mul_top_of_value_ae_eq {k : ℕ}
    (u : Wkp mu Omega p (k + 1)) (w : Wkp mu Omega ∞ (k + 1)) (v : E) {z₁ z₂ : Wkp mu Omega p k}
    (hz₁ : (value k z₁ : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => value k (lineDerivL v k u) x * value k (lowerOrder k w) x)
    (hz₂ : (value k z₂ : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => value k (lowerOrder k u) x * value k (lineDerivL v k w) x) :
    HasWeakLineDerivOn mu Omega (fun x => value (k + 1) u x * value (k + 1) w x)
      (value k (z₁ + z₂)) v := by
  refine (hasWeakLineDerivOn_value_mul_top u w v).congr_ae_deriv ?_
  filter_upwards [hz₁, hz₂, value_add_ae k z₁ z₂] with x h₁ h₂ h₃
  rw [h₃, Pi.add_apply, h₁, h₂, ← value_succ, ← value_succ]

/-! ### Products of every order -/

/-- The pointwise product of an `Lᵖ` value and an `L^∞` value is in `Lᵖ`. -/
private theorem memLp_value_mul_top {i m : ℕ} (u : Wkp mu Omega p i) (w : Wkp mu Omega ∞ m) :
    MemLp (fun x => value i u x * value m w x) p (mu.restrict Omega) :=
  (Lp.memLp (value i u)).mul (Lp.memLp (value m w))

/-- **Multiplication by `W^{k,∞}(Ω)` preserves `W^{k,p}(Ω)`.** For `u ∈ W^{k,p}(Ω)` and
`w ∈ W^{k,∞}(Ω)` some element of `W^{k,p}(Ω)` has value `u w` almost everywhere on `Ω`. For
`p = ∞` this says that `W^{k,∞}(Ω)` is closed under multiplication. -/
theorem exists_value_ae_eq_mul_top : ∀ (k : ℕ) (u : Wkp mu Omega p k) (w : Wkp mu Omega ∞ k),
    ∃ z : Wkp mu Omega p k,
      (value k z : E → ℝ) =ᵐ[mu.restrict Omega] fun x => value k u x * value k w x
  | 0, u, w => ⟨(memLp_value_mul_top u w).toLp _, by
      rw [value_zero]
      exact (memLp_value_mul_top u w).coeFn_toLp⟩
  | k + 1, u, w => by
    -- By the Leibniz rule each directional derivative of `u w` is a sum of two products of
    -- an element of `W^{k,p}(Ω)` and one of `W^{k,∞}(Ω)`, which lie in `W^{k,p}(Ω)` by induction.
    have hd : ∀ v : E, ∃ d : Wkp mu Omega p k, HasWeakLineDerivOn mu Omega
        (fun x => value (k + 1) u x * value (k + 1) w x) (value k d) v := by
      intro v
      obtain ⟨z₁, hz₁⟩ := exists_value_ae_eq_mul_top k (lineDerivL v k u) (lowerOrder k w)
      obtain ⟨z₂, hz₂⟩ := exists_value_ae_eq_mul_top k (lowerOrder k u) (lineDerivL v k w)
      exact ⟨z₁ + z₂, hasWeakLineDerivOn_value_mul_top_of_value_ae_eq u w v hz₁ hz₂⟩
    choose d hd using hd
    exact exists_value_ae_eq_of_forall_hasWeakLineDerivOn k (memLp_value_mul_top u w) d hd

/-! ### The Leibniz estimate -/

/-! ### Dividing by a factor bounded below -/

/-! ### Multiplication as a bounded bilinear map -/

end Wkp

end TauCeti
