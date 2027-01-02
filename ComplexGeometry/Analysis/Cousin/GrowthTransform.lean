module

public import ComplexGeometry.Analysis.Cousin.GrowthPartition
public import ComplexGeometry.Analysis.Cousin.CauchyGrowth

/-!
# A solution of the inhomogeneous Cauchy–Riemann equation with polynomial growth

The constant in the estimate does not depend on the degree.
-/

@[expose] public noncomputable section

open Function Filter Set TauCeti Metric MeasureTheory
open scoped Topology ComplexConjugate ContDiff

namespace ComplexGeometry.ProjectiveGrowth

def part (g : ℂ → ℂ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ := g (z ^ n) * f z

theorem support_part (g : ℂ → ℂ) (n : ℕ) (f : ℂ → ℂ) : support (part g n f) ⊆ support f := by
  intro z h
  exact right_ne_zero_of_mul h

theorem contDiff_part {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (n : ℕ) {f : ℂ → ℂ}
    (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (part g n f) :=
  ((hg.of_le (by simp)).comp (contDiff_id.pow n)).mul hf

theorem norm_part {g : ℂ → ℂ} (hg : ∀ x, ‖g x‖ * max 1 ‖x‖ ≤ 1) {n : ℕ} {f : ℂ → ℂ}
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ z, ‖f z‖ ≤ M * weight z ^ n) (z : ℂ) :
    ‖part g n f z‖ ≤ M := by
  rw [part, norm_mul]
  calc
    _ ≤ ‖g (z ^ n)‖ * (M * weight z ^ n) := by gcongr; exact hf z
    _ = ‖g (z ^ n)‖ * max 1 ‖z ^ n‖ * M := by rw [weight_pow]; ring
    _ ≤ M := mul_le_of_le_one_left hM (hg _)

theorem solution_of_compactSupport {f : ℂ → ℂ} {r M : ℝ} (hr : 1 ≤ r)
    (hs : support f ⊆ closedBall 0 r) (hc : ContDiff ℝ 1 f) (hm : ∀ z, ‖f z‖ ≤ M) :
    ∃ u : ℂ → ℂ, ContDiff ℝ 1 u ∧ (∀ z, conjWirtingerDeriv u z 1 = f z) ∧
      ∀ z, ‖u z‖ ≤ cauchyBound r * M := by
  have h := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs
  exact ⟨cauchyTransform f, h.contDiff_cauchyTransform (n := 1) hc,
    h.conjWirtingerDeriv_cauchyTransform hc, norm_cauchyTransform hr hs hc.continuous hm⟩

theorem exists_solution {f : ℂ → ℂ} {n : ℕ} {r M : ℝ} (hr : 1 ≤ r)
    (hs : support f ⊆ closedBall 0 r) (hc : ContDiff ℝ 1 f)
    (hM : 0 ≤ M) (hm : ∀ z, ‖f z‖ ≤ M * weight z ^ n) :
    ∃ u : ℂ → ℂ, ContDiff ℝ 1 u ∧ (∀ z, conjWirtingerDeriv u z 1 = f z) ∧
      ∀ z, ‖u z‖ ≤ 2 * cauchyBound r * M * weight z ^ n := by
  obtain ⟨v,hv,hve,hvb⟩ := solution_of_compactSupport hr
    ((support_part low n f).trans hs) (contDiff_part contDiff_low n hc)
    (norm_part norm_low hM hm)
  obtain ⟨w,hw,hwe,hwb⟩ := solution_of_compactSupport hr
    ((support_part high n f).trans hs) (contDiff_part contDiff_high n hc)
    (norm_part norm_high hM hm)
  have hp : ContDiff ℝ 1 (fun z : ℂ ↦ z ^ n) := contDiff_id.pow n
  refine ⟨fun z ↦ v z + z ^ n * w z, hv.add (hp.mul hw), ?_, ?_⟩
  · intro z
    have hz := hp.differentiable one_ne_zero z
    have hz' := (differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hz).mp
      ((contDiff_id.pow n : ContDiff ℂ 1 _).differentiable one_ne_zero z)
    rw [conjWirtingerDeriv_fun_add (hv.differentiable one_ne_zero z)
      ((hp.mul hw).differentiable one_ne_zero z)]
    change conjWirtingerDeriv v z 1 + conjWirtingerDeriv (fun x ↦ x ^ n • w x) z 1 = _
    rw [hve]
    rw [conjWirtingerDeriv_smul_apply hz (hw.differentiable one_ne_zero z), hz', zero_smul,
      add_zero, hwe, smul_eq_mul, part, part, ← mul_assoc, ← add_mul, low_add_high, one_mul]
  · intro z
    have hl : 0 ≤ cauchyBound r * M := mul_nonneg (cauchyBound_pos hr).le hM
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow]
    have h₁ : ‖v z‖ ≤ cauchyBound r * M * weight z ^ n :=
      (hvb z).trans (le_mul_of_one_le_right hl (one_le_pow₀ (one_le_weight z)))
    have h₂ : ‖z‖ ^ n * ‖w z‖ ≤ weight z ^ n * (cauchyBound r * M) := by
      have hz := weight_pos z
      gcongr
      · exact norm_le_weight _
      · exact hwb z
    linarith

end ComplexGeometry.ProjectiveGrowth
