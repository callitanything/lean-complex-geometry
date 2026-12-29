/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/BumpFunction/LatticePartition.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.Analysis.InnerProductSpace.Euclidean.IntegerPoints
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.PSeries.Shifted
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.Topology.Algebra.InfiniteSum.PiProd

/-!
# A smooth partition of unity by integer translates

This file constructs a smooth function `χ = TauCeti.latticeBump n` on `ℝⁿ` whose integer
translates form a partition of unity: `∑_{j ∈ ℤⁿ} χ(x - j) = 1` for every `x`
(`TauCeti.hasSum_latticeBump_sub`), with `0 ≤ χ ≤ 1` and `χ(x) = 0` unless every coordinate of
`x` lies in `(-1, 1)`. All translates are the same function moved around, so every derivative
bound for `χ` holds uniformly for the whole family. This is what makes such a partition useful
for decomposing operators into pieces localized at unit scale, as in the proof of the
Calderón–Vaillancourt theorem, where the estimates for each piece must be independent of where
it sits.

The construction is a product of one-dimensional bumps
`TauCeti.latticeBump₁ t = ψ(t + 1) - ψ(t)` for the smooth transition function `ψ` from `0` to
`1` on `[0, 1]` (`Real.smoothTransition`); their integer translates telescope to `1`.

## Main declarations

* `TauCeti.latticeBump n`: the smooth function `χ(x) = ∏ᵢ latticeBump₁ (xᵢ)`.
* `TauCeti.hasSum_latticeBump_sub`: `∑_{j ∈ ℤⁿ} χ(x - j) = 1`.
* `TauCeti.abs_lt_one_of_latticeBump_ne_zero`: `χ(x) ≠ 0` implies `|xᵢ| < 1` for every `i`.
* `TauCeti.tsupport_latticeBump_subset`: `χ` is supported in the closed ball of radius `√n`.
* `TauCeti.abs_le_one_of_mem_tsupport_latticeBump`: `χ` is supported in the closed cube
  `[-1, 1]ⁿ`.
* `TauCeti.abs_sub_le_one_of_latticeBump_mul_ne_zero`: two integer translates of `χ` overlap only
  if their centres differ by at most one in every coordinate.
* `TauCeti.card_filter_sub_latticePoint_mem_tsupport_le`: a point lies in the closed supports of
  at most `3ⁿ` translates of `χ`.
* `TauCeti.exists_finset_forall_latticeBump_sub_eq_zero`: only finitely many translates of `χ`
  meet a bounded set, and `TauCeti.sum_latticeBump_sub_eq_one_of_forall_notMem`: a finite sum of
  translates containing all those not vanishing at a point is `1` there.
* `TauCeti.latticeWeight`: the summable weight `∏ᵢ (1 + |dᵢ|)⁻²` on `ℤⁿ`, which dominates the
  lattice sums of `(1 + ‖x - j‖²)⁻ⁿ` uniformly in `x`
  (`TauCeti.tsum_one_add_norm_sub_latticePoint_sq_pow_inv_le`). Moving `x` by at most one
  changes these weights by at most the factor `4ⁿ`
  (`TauCeti.one_add_norm_sub_latticePoint_sq_pow_inv_le_of_dist_le_one`).
* `TauCeti.contDiff_latticeBump_sub`, `TauCeti.hasTemperateGrowth_latticeBump_sub`: the
  translates `χ(· - j)` are smooth and of temperate growth, and
  `TauCeti.exists_norm_iteratedFDeriv_latticeBump_sub_le` bounds their derivatives independently
  of `j`.
* `TauCeti.norm_iteratedFDeriv_sum_latticeBump_sub_le`: the finite sums of translates of `χ` have
  derivatives bounded independently of the set of translates; so do these sums minus `1`
  (`TauCeti.norm_iteratedFDeriv_sum_latticeBump_sub_sub_one_le`).
-/

public section

open Finset Real

namespace TauCeti

/-! ### The one-dimensional bump -/

/-- The one-dimensional bump `ψ(t + 1) - ψ(t)` built from the smooth transition function `ψ`.
Its integer translates sum to one (`TauCeti.hasSum_latticeBump₁_sub`). -/
noncomputable def latticeBump₁ (t : ℝ) : ℝ :=
  smoothTransition (t + 1) - smoothTransition t

theorem latticeBump₁_def (t : ℝ) : latticeBump₁ t = smoothTransition (t + 1) - smoothTransition t :=
  (rfl)

theorem contDiff_latticeBump₁ {k : ℕ∞} : ContDiff ℝ k latticeBump₁ :=
  (smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub smoothTransition.contDiff

theorem latticeBump₁_nonneg (t : ℝ) : 0 ≤ latticeBump₁ t :=
  sub_nonneg.2 (smoothTransition.monotone (by linarith))

theorem latticeBump₁_le_one (t : ℝ) : latticeBump₁ t ≤ 1 := by
  have h₁ := smoothTransition.le_one (t + 1)
  have h₀ := smoothTransition.nonneg t
  rw [latticeBump₁_def]
  linarith

theorem latticeBump₁_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : latticeBump₁ t = 0 := by
  rcases le_abs'.1 ht with ht | ht
  · rw [latticeBump₁_def, smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · rw [latticeBump₁_def, smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le ht, sub_self]

theorem abs_lt_one_of_latticeBump₁_ne_zero {t : ℝ} (ht : latticeBump₁ t ≠ 0) : |t| < 1 :=
  lt_of_not_ge fun h ↦ ht (latticeBump₁_eq_zero_of_one_le_abs h)

/-- At each `t`, the integer translates `latticeBump₁ (t - k)` vanish except for `k = ⌊t⌋` and
`k = ⌊t⌋ + 1`, and those two sum to one. -/
private theorem latticeBump₁_sub_eq_zero (t : ℝ) {k : ℤ}
    (hk : k ∉ ({⌊t⌋, ⌊t⌋ + 1} : Finset ℤ)) : latticeBump₁ (t - k) = 0 := by
  simp only [mem_insert, mem_singleton, not_or] at hk
  refine latticeBump₁_eq_zero_of_one_le_abs ?_
  rcases lt_or_gt_of_ne hk.1 with h | h
  · have : (k : ℝ) + 1 ≤ ⌊t⌋ := by exact_mod_cast h
    have := Int.floor_le t
    rw [le_abs]
    left
    linarith
  · have : (⌊t⌋ : ℝ) + 2 ≤ k := by
      have : ⌊t⌋ + 2 ≤ k := by omega
      exact_mod_cast this
    have := Int.lt_floor_add_one t
    rw [le_abs]
    right
    linarith

private theorem sum_latticeBump₁_sub (t : ℝ) :
    ∑ k ∈ ({⌊t⌋, ⌊t⌋ + 1} : Finset ℤ), latticeBump₁ (t - k) = 1 := by
  rw [sum_pair (by omega)]
  have h₁ := Int.floor_le t
  have h₂ := Int.lt_floor_add_one t
  have e : t - ((⌊t⌋ + 1 : ℤ) : ℝ) + 1 = t - ⌊t⌋ := by push_cast; ring
  rw [latticeBump₁_def, latticeBump₁_def, e, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (x := t - ((⌊t⌋ + 1 : ℤ) : ℝ)) (by push_cast; linarith)]
  ring

/-! ### The bump on `ℝⁿ` -/

variable (n : ℕ)

/-- The smooth function `χ(x) = ∏ᵢ latticeBump₁ (xᵢ)` on `ℝⁿ`, whose integer translates form a
partition of unity (`TauCeti.hasSum_latticeBump_sub`). -/
noncomputable def latticeBump (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i, latticeBump₁ (x i)

variable {n}

theorem latticeBump_def (x : EuclideanSpace ℝ (Fin n)) :
    latticeBump n x = ∏ i, latticeBump₁ (x i) :=
  (rfl)

theorem contDiff_latticeBump {k : ℕ∞} : ContDiff ℝ k (latticeBump n) :=
  contDiff_prod fun i _ ↦ contDiff_latticeBump₁.comp
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem latticeBump_nonneg (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ latticeBump n x :=
  prod_nonneg fun _ _ ↦ latticeBump₁_nonneg _

theorem latticeBump_le_one (x : EuclideanSpace ℝ (Fin n)) : latticeBump n x ≤ 1 :=
  prod_le_one₀ (fun _ _ ↦ latticeBump₁_nonneg _) fun _ _ ↦ latticeBump₁_le_one _

/-- The bump vanishes unless every coordinate lies in `(-1, 1)`. -/
theorem abs_lt_one_of_latticeBump_ne_zero {x : EuclideanSpace ℝ (Fin n)}
    (hx : latticeBump n x ≠ 0) (i : Fin n) : |x i| < 1 :=
  abs_lt_one_of_latticeBump₁_ne_zero (prod_ne_zero_iff.1 hx i (mem_univ i))

private theorem norm_lt_of_latticeBump_ne_zero {x : EuclideanSpace ℝ (Fin n)}
    (hx : latticeBump n x ≠ 0) : ‖x‖ < √n ∨ n = 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact .inr hn
  left
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_lt_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
  calc ∑ i, ‖x i‖ ^ 2 < ∑ _i : Fin n, (1 : ℝ) := by
        refine sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, mem_univ _⟩ fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_lt_one_iff_abs_lt_one, abs_abs]
        exact abs_lt_one_of_latticeBump_ne_zero hx i
    _ = n := by simp

/-- The bump is supported in the closed ball of radius `√n` about the origin. -/
theorem tsupport_latticeBump_subset :
    tsupport (latticeBump n) ⊆ Metric.closedBall 0 √n := by
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  rcases norm_lt_of_latticeBump_ne_zero hx with h | rfl
  · exact h.le
  · simp [Subsingleton.elim x 0]

theorem hasCompactSupport_latticeBump : HasCompactSupport (latticeBump n) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 √n)
    (subset_tsupport _ |>.trans tsupport_latticeBump_subset)

/-- The integer translates of the bump are smooth. -/
theorem contDiff_latticeBump_sub {k : ℕ∞} (j : Fin n → ℤ) :
    ContDiff ℝ k fun y ↦ latticeBump n (y - latticePoint j) :=
  contDiff_latticeBump.comp (contDiff_id.sub contDiff_const)

/-- A translate `χ(x - c)` of the bump is nonzero only on the closed ball of radius `√n` about
`c`. -/
theorem mem_closedBall_of_latticeBump_sub_ne_zero {x c : EuclideanSpace ℝ (Fin n)}
    (h : latticeBump n (x - c) ≠ 0) : x ∈ Metric.closedBall c √n := by
  have := tsupport_latticeBump_subset (subset_tsupport _ h)
  rwa [mem_closedBall_zero_iff, ← dist_eq_norm] at this

/-- The product of two values of the bump has norm at most one. -/
theorem norm_latticeBump_mul_le (x y : EuclideanSpace ℝ (Fin n)) :
    ‖latticeBump n x * latticeBump n y‖ ≤ 1 := by
  rw [norm_mul, Real.norm_of_nonneg (latticeBump_nonneg x),
    Real.norm_of_nonneg (latticeBump_nonneg y)]
  calc latticeBump n x * latticeBump n y ≤ 1 * 1 :=
        mul_le_mul (latticeBump_le_one x) (latticeBump_le_one y) (latticeBump_nonneg y)
          zero_le_one
    _ = 1 := one_mul 1

/-- Two integer translates of the bump overlap only if their centres differ by at most one in
every coordinate. -/
theorem abs_sub_le_one_of_latticeBump_mul_ne_zero {x : EuclideanSpace ℝ (Fin n)}
    {j j' : Fin n → ℤ}
    (h : latticeBump n (x - latticePoint j) * latticeBump n (x - latticePoint j') ≠ 0)
    (i : Fin n) : |j i - j' i| ≤ 1 := by
  have h₁ := abs_lt_one_of_latticeBump_ne_zero (left_ne_zero_of_mul h) i
  have h₂ := abs_lt_one_of_latticeBump_ne_zero (right_ne_zero_of_mul h) i
  simp only [PiLp.sub_apply, latticePoint_apply] at h₁ h₂
  have : |(j i : ℝ) - j' i| < 2 := by
    rw [abs_lt] at h₁ h₂ ⊢
    constructor <;> linarith
  have : |j i - j' i| < 2 := by exact_mod_cast this
  omega

/-- Two integer translates of the bump whose centres differ by more than one in some coordinate
have product zero. -/
theorem latticeBump_mul_eq_zero_of_one_lt_abs {j j' : Fin n → ℤ} {i : Fin n}
    (h : 1 < |j i - j' i|) (x : EuclideanSpace ℝ (Fin n)) :
    latticeBump n (x - latticePoint j) * latticeBump n (x - latticePoint j') = 0 :=
  by_contra fun h' ↦ (abs_sub_le_one_of_latticeBump_mul_ne_zero h' i).not_gt h

/-- **The integer translates of `latticeBump n` form a partition of unity:**
`∑_{j ∈ ℤⁿ} χ(x - j) = 1`. -/
theorem hasSum_latticeBump_sub (x : EuclideanSpace ℝ (Fin n)) :
    HasSum (fun j : Fin n → ℤ ↦ latticeBump n (x - latticePoint j)) 1 := by
  classical
  let t : Fin n → Finset ℤ := fun i ↦ {⌊x i⌋, ⌊x i⌋ + 1}
  have hsum : ∑ j ∈ Fintype.piFinset t, latticeBump n (x - latticePoint j) = 1 := by
    simp only [latticeBump_def, PiLp.sub_apply, latticePoint_apply]
    rw [← prod_univ_sum t fun i k ↦ latticeBump₁ (x i - k)]
    exact prod_eq_one fun i _ ↦ sum_latticeBump₁_sub (x i)
  rw [← hsum]
  refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
  obtain ⟨i, hi⟩ : ∃ i, j i ∉ t i := by simpa [Fintype.mem_piFinset] using hj
  exact prod_eq_zero (mem_univ i) (by simpa using latticeBump₁_sub_eq_zero (x i) hi)

/-! ### A summable weight on the lattice -/

/-- The weight `∏ᵢ (1 + |dᵢ|)⁻²` on `ℤⁿ`, which is summable (`TauCeti.summable_latticeWeight`).
It dominates the sums over the lattice of functions decaying like `(1 + ‖x - j‖)⁻²ⁿ`. -/
noncomputable def latticeWeight (d : Fin n → ℤ) : ℝ :=
  ∏ i, ((1 + |(d i : ℝ)|) ^ 2)⁻¹

theorem latticeWeight_def (d : Fin n → ℤ) : latticeWeight d = ∏ i, ((1 + |(d i : ℝ)|) ^ 2)⁻¹ :=
  (rfl)

theorem latticeWeight_nonneg (d : Fin n → ℤ) : 0 ≤ latticeWeight d :=
  prod_nonneg fun _ _ ↦ by positivity

theorem summable_latticeWeight : Summable (latticeWeight (n := n)) := by
  refine Summable.prod_pi_of_nonneg (ι := Fin n) (f := fun _ (m : ℤ) ↦ ((1 + |(m : ℝ)|) ^ 2)⁻¹)
    (fun _ ↦ ?_) fun _ m ↦ by positivity
  refine (summable_one_add_abs_int_rpow (r := -2) (by norm_num)).congr fun m ↦ ?_
  rw [Real.rpow_neg (by positivity)]
  norm_cast

/-! ### Derivatives of the translates -/

end TauCeti
