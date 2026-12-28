module

public import ComplexGeometry.Analysis.Preparation.DiscCauchy
public import ComplexGeometry.Analysis.Preparation.AnalyticCoefficients
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# The polynomial part of a Cauchy integral

The coefficients are finite combinations of moments on one fixed circle.
This also works when the boundary function has poles in the interior.
-/

@[expose] public noncomputable section

open Filter Metric Polynomial Set Real Complex
open scoped Topology

namespace ComplexGeometry

def circleMoment (A : ℂ → ℂ) (c : ℂ) (r : ℝ) (m : ℕ) : ℂ :=
  (2 * π * I)⁻¹ * ∮ w in C(c,r), w ^ m * A w

/-- Integrate the divided difference of a polynomial against the boundary data. -/
def cauchyRemainder (p : ℂ[X]) (d : ℕ) (A : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℂ[X] :=
  ∑ k ∈ Finset.range (d + 1), ∑ j ∈ Finset.range k,
    C (p.coeff k * circleMoment A c r (k - 1 - j)) * X ^ j

theorem degree_cauchyRemainder_lt (p : ℂ[X]) (d : ℕ) (A : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    (cauchyRemainder p d A c r).degree < (d : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  simp only [cauchyRemainder, finsetSum_coeff, coeff_C_mul_X_pow]
  apply Finset.sum_eq_zero
  intro k hk
  apply Finset.sum_eq_zero
  intro j hj
  rw [ite_eq_right (ne_of_gt ((Finset.mem_range.mp hj).trans_le
    ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans hm)))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {a : E} {A : E × ℂ → ℂ} {c : ℂ} {r : ℝ}

theorem analyticAt_circleMoment (hr : 0 < r)
    (ha : ∀ w ∈ sphere c r, AnalyticAt ℂ A (a,w)) (m : ℕ) :
    AnalyticAt ℂ (fun x ↦ circleMoment (fun w ↦ A (x,w)) c r m) a := by
  have hh (w) (hw : w ∈ sphere c |r|) :
      AnalyticAt ℂ (fun p : E × ℂ ↦ p.2 ^ m * A p) (a,w) := by
    rw [abs_of_pos hr] at hw
    exact (analyticAt_snd.pow m).mul (ha w hw)
  exact analyticAt_const.mul (TauCeti.analyticAt_circleIntegral hh)

theorem isWeierstrassRemainderAt_cauchyRemainder {P : E → ℂ[X]} (d : ℕ)
    (hr : 0 < r) (ha : ∀ w ∈ sphere c r, AnalyticAt ℂ A (a,w))
    (hp : AnalyticCoefficientsAt P a) :
    IsWeierstrassRemainderAt
      (fun x ↦ cauchyRemainder (P x) d (fun w ↦ A (x,w)) c r) a d := by
  refine ⟨fun m ↦ ?_, Eventually.of_forall fun _ ↦ degree_cauchyRemainder_lt _ _ _ _ _⟩
  simp only [cauchyRemainder, finsetSum_coeff, coeff_C_mul_X_pow]
  apply Finset.analyticAt_fun_sum
  intro k _
  apply Finset.analyticAt_fun_sum
  intro j _
  by_cases h : m = j
  · simp only [ite_eq_left h]
    exact (hp k).mul (analyticAt_circleMoment hr ha _)
  · simp only [ite_eq_right h]
    exact analyticAt_const

end ComplexGeometry
