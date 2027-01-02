module

public import ComplexGeometry.Analysis.Gluing.Arc.ArcSubstitution
import ComplexGeometry.Analysis.Gluing.Majorant.NonlinearSum

/-!
# Norm of a nonlinear coefficient in terms of scalar coefficient bounds
-/

@[expose] public noncomputable section

open Function Finset
open scoped Topology NNReal ENNReal

namespace ComplexGeometry.SeriesMajorant

variable {V W Y : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

variable {n : ℕ} {A : ℕ → ℝ} {a : ℕ → V} {B R w : ℝ}

theorem prod_weight (c : Composition n) (A : ℕ → ℝ) (w : ℝ) :
    (∏ i, A (c.blocksFun i) * w ^ c.blocksFun i) =
      (∏ i, A (c.blocksFun i)) * w ^ n := by
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, c.sum_blocksFun]

theorem norm_remainder {q : FormalMultilinearSeries ℂ V W}
    (hp : ∀ m, 2 ≤ m → ‖q m‖ ≤ B * R ^ m)
    (ha : ∀ k, 0 < k → k < n → ‖a k‖ ≤ A k * w ^ k) :
    ‖remainder q a n‖ ≤ B * nonlinear R A n * w ^ n := by
  rw [remainder, nonlinear, mul_sum, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun c hc ↦ ?_)
  have h := (q c.length).le_opNorm (fun i ↦ a (c.blocksFun i))
  have hle : (∏ i, ‖a (c.blocksFun i)‖) ≤ ∏ i, A (c.blocksFun i) * w ^ c.blocksFun i :=
    prod_le_prod₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦
      ha _ (c.one_le_blocksFun i) (block_lt hc i))
  have hb := hp _ (mem_higher.mp hc)
  have he := h.trans (mul_le_mul hb hle (prod_nonneg fun _ _ ↦ norm_nonneg _)
    ((norm_nonneg _).trans hb))
  rw [prod_weight] at he
  exact he.trans (le_of_eq (by ring))

theorem substArc_congr (q : FormalMultilinearSeries ℂ V W) {a b : ℕ → V}
    (h : ∀ k, 0 < k → k ≤ n → a k = b k) :
    substArc q a n = substArc q b n := by
  rw [substArc_eq,substArc_eq]
  refine sum_congr rfl fun c _ ↦ congrArg (q c.length) (funext fun i ↦ ?_)
  exact h _ (c.one_le_blocksFun i) (c.blocksFun_le i)

theorem remainder_one (q : FormalMultilinearSeries ℂ V W) (a : ℕ → V) :
    remainder q a 1 = 0 := by
  have he : higher 1 = ∅ := by
    ext c
    have := c.length_le
    simp [mem_higher, show ¬ 2 ≤ c.length by omega]
  simp [remainder, he]

end ComplexGeometry.SeriesMajorant
