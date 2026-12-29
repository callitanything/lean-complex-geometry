/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/IteratedFDeriv/Homogeneous.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Topology.MetricSpace.Holder

/-!
# Iterated derivatives of homogeneous maps

Let `f (x, ξ)` be a map on `E × F` that is `C^n` on `ξ ≠ 0` and positively homogeneous of degree
`m` in `ξ`, that is `f (x, t • ξ) = t ^ m • f (x, ξ)` for `t > 0` and `ξ ≠ 0`. Differentiating the
homogeneity relation shows that its derivatives in `j` directions in `x` and `l` directions in `ξ`
are homogeneous of degree `m - l` in `ξ`
(`TauCeti.iteratedFDeriv_append_smul_snd_of_smul_snd_eq`). When `F` is proper (for instance
finite-dimensional), the derivatives are bounded on the compact sets `K × {‖ξ‖ = 1}`, and rescaling
`ξ` to the unit sphere gives the estimate `≤ C ‖ξ‖ ^ (m - l)` for `x ∈ K` and `ξ ≠ 0`
(`TauCeti.exists_norm_iteratedFDeriv_append_le_of_smul_snd_eq`).

For a map `m` on a proper real normed space that is `C^N` away from the origin and homogeneous of
degree `0`, that is `m (t • ξ) = m ξ` for every `t > 0`, this gives the decay
`‖D^k m ξ‖ ≤ A / ‖ξ‖ ^ k` for `k ≤ N` (`TauCeti.exists_norm_iteratedFDeriv_le_div_pow_of_smul_eq`).
This is Mihlin's condition for a Fourier multiplier symbol, so every symbol that is smooth away
from the origin and homogeneous of degree `0` is an `Lᵖ` multiplier for `1 < p < ∞`. The same
estimates for homogeneous symbols of any degree underlie the symbol classes of pseudodifferential
operators. In one variable and integer degree `d`, with homogeneity required only away from the
origin, the derivatives satisfy `‖D^k m ξ‖ ≤ A ‖ξ‖ ^ (d - k)`
(`TauCeti.exists_norm_iteratedFDeriv_le_mul_zpow_of_smul_eq`).

In degree `d ≤ 0` the derivatives are bounded away from the origin. Hence a globally `C^N` map that
agrees with such a homogeneous map outside a ball has bounded derivatives of every order up to `N`
(`TauCeti.exists_norm_iteratedFDeriv_le_of_eq_of_smul_eq`). Examples are the winding phases
`(z / |z|) ^ m` and the angular form `dθ` on the plane, after a cutoff near the origin.

## Main results

* `TauCeti.iteratedFDeriv_two_self_eq_smul_of_eventuallyEq`: second-order local Euler homogeneity
  identity `iteratedFDeriv 𝕜 2 f x ![x, x] = w'' • f x` when `f (t • x) = w t • f x` near `t = 1`.
* `TauCeti.iteratedFDeriv_smul_snd_of_smul_snd_eq`: homogeneity of the derivatives.
* `TauCeti.norm_iteratedFDeriv_smul_of_homogeneous`: operator-norm scaling for a homogeneous
  map on an arbitrary normed source, without a parameter or properness assumption.
* `TauCeti.iteratedFDeriv_at_zero_eq_zero_of_homogeneous`: the derivatives of a homogeneous map at
  the origin vanish in every order other than its degree.
* `TauCeti.exists_norm_iteratedFDeriv_le_of_smul_snd_eq`: for `x` in a compact set and `ξ ≠ 0`,
  the derivative of order `k` in directions `v` is bounded by
  `C ‖ξ‖ ^ m ∏ ‖((v i).1, ‖ξ‖⁻¹ • (v i).2)‖`, that is by `C ‖ξ‖ ^ m` once the `ξ`-components of
  the directions are rescaled by `‖ξ‖⁻¹`.
* `TauCeti.exists_norm_iteratedFDeriv_append_le_of_smul_snd_eq`: the estimate
  `‖∂_x^j ∂_ξ^l f (x, ξ)‖ ≤ C ‖ξ‖ ^ (m - l)` for `x` in a compact set and `ξ ≠ 0`.
* `TauCeti.exists_norm_iteratedFDeriv_le_mul_zpow_of_smul_eq`: the estimate
  `‖D^k m ξ‖ ≤ A ‖ξ‖ ^ (d - k)` for maps homogeneous of integer degree `d` away from the origin.
* `TauCeti.exists_norm_iteratedFDeriv_le_div_pow_of_smul_eq`: Mihlin's condition for maps
  homogeneous of degree `0`.
* `TauCeti.exists_norm_iteratedFDeriv_le_of_eq_of_smul_eq`: bounded derivatives for maps that are
  homogeneous of degree `d ≤ 0` outside a ball.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter IV, §3.
* M. E. Taylor, *Pseudodifferential Operators*, Lecture I, (1.15)–(1.17).
-/

public section

open scoped NNReal Topology
open Metric

namespace TauCeti

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E × F → G} {m : ℝ}
  {n : WithTop ℕ∞}

/-- The derivatives of a map `f (x, ξ)` that is positively homogeneous of degree `m` in `ξ` are
homogeneous: rescaling `ξ` by `t > 0`, together with the `ξ`-components of the directions,
multiplies the derivative by `t ^ m`. -/
theorem iteratedFDeriv_smul_snd_of_smul_snd_eq
    (hhom : ∀ x ξ, ξ ≠ 0 → ∀ t : ℝ, 0 < t → f (x, t • ξ) = t ^ m • f (x, ξ)) {k : ℕ}
    {x : E} {ξ : F} (hξ : ξ ≠ 0) {t : ℝ} (ht : 0 < t) (v : Fin k → E × F) :
    iteratedFDeriv ℝ k f (x, t • ξ) (fun i => ((v i).1, t • (v i).2)) =
      t ^ m • iteratedFDeriv ℝ k f (x, ξ) v := by
  set U : Set (E × F) := {p | p.2 ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun continuous_snd continuous_const
  let S : (E × F) ≃L[ℝ] (E × F) :=
    (ContinuousLinearEquiv.refl ℝ E).prodCongr
      (ContinuousLinearEquiv.smulLeft (M₁ := F) (Units.mk0 t ht.ne'))
  let T : G ≃L[ℝ] G :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (t ^ m) (Real.rpow_pos_of_pos ht m).ne')
  have hSapply : ∀ p, S p = (p.1, t • p.2) := fun _ => rfl
  have hS : S ⁻¹' U = U := by
    ext p
    simp [U, hSapply, ht.ne']
  have hξ' : (x, ξ) ∈ U := hξ
  have hSξ : S (x, ξ) ∈ U := by
    rw [hSapply]
    exact smul_ne_zero ht.ne' hξ
  have hcomp : iteratedFDerivWithin ℝ k (f ∘ S) U (x, ξ) =
      iteratedFDerivWithin ℝ k (T ∘ f) U (x, ξ) :=
    iteratedFDerivWithin_congr (fun p hp => hhom p.1 p.2 hp t ht) hξ' k
  have key := S.iteratedFDerivWithin_comp_right f hU.uniqueDiffOn hSξ k
  rw [hS, hcomp, T.iteratedFDerivWithin_comp_left f hU.uniqueDiffOn hξ' k,
    iteratedFDerivWithin_of_isOpen k hU hξ', iteratedFDerivWithin_of_isOpen k hU hSξ] at key
  have := congr($key v)
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hSapply] at this
  exact this.symm

/-- Let `f (x, ξ)` be `C^n` on `ξ ≠ 0` and positively homogeneous of degree `m` in `ξ`, with `ξ`
in a proper space. For `x` in a compact set and `ξ ≠ 0`, its derivatives of order `k ≤ n` are
bounded by `C ‖ξ‖ ^ m`, once the `ξ`-components of the directions are rescaled by `‖ξ‖⁻¹`. -/
theorem exists_norm_iteratedFDeriv_le_of_smul_snd_eq [ProperSpace F] {K : Set E}
    (hK : IsCompact K) (hf : ContDiffOn ℝ n f {p | p.2 ≠ 0})
    (hhom : ∀ x ξ, ξ ≠ 0 → ∀ t : ℝ, 0 < t → f (x, t • ξ) = t ^ m • f (x, ξ)) {k : ℕ}
    (hk : k ≤ n) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ, ξ ≠ 0 → ∀ v : Fin k → E × F,
      ‖iteratedFDeriv ℝ k f (x, ξ) v‖ ≤ C * ‖ξ‖ ^ m * ∏ i, ‖((v i).1, ‖ξ‖⁻¹ • (v i).2)‖ := by
  have hU : IsOpen {p : E × F | p.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  -- The derivative is bounded on the compact set `K × sphere 0 1`.
  have hc : ContinuousOn (iteratedFDeriv ℝ k f) {p | p.2 ≠ 0} :=
    (hf.continuousOn_iteratedFDerivWithin hk hU.uniqueDiffOn).congr fun _ hp =>
      (iteratedFDerivWithin_of_isOpen k hU hp).symm
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_sphere 0 1)).exists_bound_of_continuousOn
    (hc.mono fun p hp => ne_zero_of_mem_unit_sphere ⟨p.2, hp.2⟩)
  refine ⟨max C 0, le_max_right _ _, fun x hx ξ hξ v => ?_⟩
  -- By homogeneity the derivative at `ξ` is `‖ξ‖ ^ m` times that at `θ = ‖ξ‖⁻¹ • ξ`.
  have hnξ : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  set θ : F := ‖ξ‖⁻¹ • ξ
  have hθ : θ ≠ 0 := smul_ne_zero (inv_ne_zero hnξ.ne') hξ
  have hξθ : ξ = ‖ξ‖ • θ := by simp [θ, smul_smul, hnξ.ne']
  have hv : v = fun i => (((v i).1, ‖ξ‖⁻¹ • (v i).2).1, ‖ξ‖ • ((v i).1, ‖ξ‖⁻¹ • (v i).2).2) := by
    ext1 i
    simp [smul_smul, hnξ.ne']
  have hbound : ‖iteratedFDeriv ℝ k f (x, θ)‖ ≤ max C 0 :=
    (hC (x, θ) ⟨hx, by simp [θ, norm_smul, hnξ.ne']⟩).trans (le_max_left _ _)
  calc ‖iteratedFDeriv ℝ k f (x, ξ) v‖
      = ‖ξ‖ ^ m * ‖iteratedFDeriv ℝ k f (x, θ) fun i => ((v i).1, ‖ξ‖⁻¹ • (v i).2)‖ := by
        conv_lhs => rw [hξθ, hv]
        rw [iteratedFDeriv_smul_snd_of_smul_snd_eq hhom hθ hnξ, norm_smul,
          Real.norm_of_nonneg (Real.rpow_nonneg hnξ.le _)]
    _ ≤ ‖ξ‖ ^ m * (max C 0 * ∏ i, ‖((v i).1, ‖ξ‖⁻¹ • (v i).2)‖) := by
        gcongr
        exact ((iteratedFDeriv ℝ k f (x, θ)).le_opNorm _).trans (by gcongr)
    _ = max C 0 * ‖ξ‖ ^ m * ∏ i, ‖((v i).1, ‖ξ‖⁻¹ • (v i).2)‖ := by ring

/-- Let `f (x, ξ)` be `C^n` on `ξ ≠ 0` and positively homogeneous of degree `m` in `ξ`, with `ξ`
in a proper space. Its derivatives in `j` directions `u` in `x` and `l` directions `w` in `ξ`,
with `j + l ≤ n`, are bounded by `C ‖ξ‖ ^ (m - l) ∏ ‖u i‖ ∏ ‖w i‖` for `x` in a compact set and
`ξ ≠ 0`. -/
theorem exists_norm_iteratedFDeriv_append_le_of_smul_snd_eq [ProperSpace F] {K : Set E}
    (hK : IsCompact K) (hf : ContDiffOn ℝ n f {p | p.2 ≠ 0})
    (hhom : ∀ x ξ, ξ ≠ 0 → ∀ t : ℝ, 0 < t → f (x, t • ξ) = t ^ m • f (x, ξ)) {j l : ℕ}
    (hk : j + l ≤ n) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ, ξ ≠ 0 → ∀ (u : Fin j → E) (w : Fin l → F),
      ‖iteratedFDeriv ℝ (j + l) f (x, ξ) (Fin.append (fun i => (u i, 0)) (fun i => (0, w i)))‖ ≤
        C * ‖ξ‖ ^ (m - l) * (∏ i, ‖u i‖) * ∏ i, ‖w i‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_le_of_smul_snd_eq hK hf hhom (mod_cast hk)
  refine ⟨C, hC, fun x hx ξ hξ u w => (h x hx ξ hξ _).trans_eq ?_⟩
  have hprod : ∏ i, ‖((Fin.append (fun i => (u i, (0 : F))) (fun i => ((0 : E), w i)) i).1,
      ‖ξ‖⁻¹ • (Fin.append (fun i => (u i, (0 : F))) (fun i => ((0 : E), w i)) i).2)‖ =
      (∏ i, ‖u i‖) * (‖ξ‖⁻¹ ^ l * ∏ i, ‖w i‖) := by
    rw [Fin.prod_univ_add]
    simp [norm_smul, Finset.prod_mul_distrib, mul_nonneg]
  rw [hprod, Real.rpow_sub (norm_pos_iff.mpr hξ), Real.rpow_natCast, inv_pow]
  ring

end TauCeti
