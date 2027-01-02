module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # A logarithmic height for diagonal scaling -/

@[expose] public section

open Function Set Topology

noncomputable section

namespace ComplexGeometry

abbrev PuncturedComplexPair := {v : ℂ × ℂ // v ≠ 0}

/-- A weighted size on the punctured plane, including the coordinate axes. -/
def weightedPairSize (r : ℝ) (v : PuncturedComplexPair) : ℝ :=
  ‖v.val.1‖ + ‖v.val.2‖ ^ r

/-- The weighted size is positive even when either coordinate vanishes. -/
theorem weightedPairSize_pos {r : ℝ} (v : PuncturedComplexPair) :
    0 < weightedPairSize r v := by
  by_cases h₁ : v.val.1 = 0
  · have h₂ : v.val.2 ≠ 0 := by
      intro h₂
      apply v.property
      apply Prod.ext <;> simp [h₁, h₂]
    have hp := Real.rpow_pos_of_pos (norm_pos_iff.mpr h₂) r
    dsimp [weightedPairSize]
    positivity
  · have hp := norm_pos_iff.mpr h₁
    have hq : 0 ≤ ‖v.val.2‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
    dsimp [weightedPairSize]
    positivity

/-- The weighted size is continuous for positive real weights. -/
theorem weightedPairSize_continuous {r : ℝ} (hr : 0 < r) :
    Continuous (weightedPairSize r) := by
  have h₁ : Continuous (fun v : PuncturedComplexPair ↦ ‖v.val.1‖) :=
    (continuous_fst.comp continuous_subtypeVal).norm
  have h₂ : Continuous (fun v : PuncturedComplexPair ↦ ‖v.val.2‖ ^ r) :=
    (Real.continuous_rpow_const hr.le).comp (continuous_snd.comp continuous_subtypeVal).norm
  exact h₁.add h₂

/-- Logarithmic height, normalized by a positive scale different from one. -/
def weightedPairHeight (r a : ℝ) (v : PuncturedComplexPair) : ℝ :=
  Real.log (weightedPairSize r v) / Real.log a

/-- The height is continuous on the punctured plane. -/
theorem weightedPairHeight_continuous {r : ℝ} (hr : 0 < r) (a : ℝ) :
    Continuous (weightedPairHeight r a) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  exact ((weightedPairSize_continuous hr).continuousAt.log
    (ne_of_gt (weightedPairSize_pos v))).div_const _

/-- Coordinatewise multiplication by nonzero complex numbers preserves the puncture. -/
def scaleComplexPair (g : ℂˣ × ℂˣ) (v : PuncturedComplexPair) : PuncturedComplexPair :=
  ⟨((g.1 : ℂ) * v.val.1, (g.2 : ℂ) * v.val.2), by
    intro hz
    have h₁ : (g.1 : ℂ) * v.val.1 = 0 := congrArg Prod.fst hz
    have h₂ : (g.2 : ℂ) * v.val.2 = 0 := congrArg Prod.snd hz
    apply v.property
    apply Prod.ext
    · exact (mul_eq_zero.mp h₁).resolve_left (Units.ne_zero _)
    · exact (mul_eq_zero.mp h₂).resolve_left (Units.ne_zero _)⟩

/-- The weighted size scales by one common factor under compatible diagonal scalings. -/
theorem weightedPairSize_scale (g : ℂˣ × ℂˣ) (v : PuncturedComplexPair)
    {a b r : ℝ} (hb : 0 < b)
    (hbr : b ^ r = a) (n : ℤ)
    (hg₁ : ‖(g.1 : ℂ)‖ = a ^ n) (hg₂ : ‖(g.2 : ℂ)‖ = b ^ n) :
    weightedPairSize r (scaleComplexPair g v) = a ^ n * weightedPairSize r v := by
  simp only [weightedPairSize, scaleComplexPair, norm_mul, hg₁, hg₂]
  rw [Real.mul_rpow (zpow_nonneg hb.le _) (norm_nonneg _),
    ← Real.rpow_zpow_comm hb.le r n, hbr]
  ring

/-- Compatible scalings translate the logarithmic height by their common exponent. -/
theorem weightedPairHeight_scale (g : ℂˣ × ℂˣ) (v : PuncturedComplexPair)
    {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (ha1 : a ≠ 1)
    (hbr : b ^ r = a) (n : ℤ)
    (hg₁ : ‖(g.1 : ℂ)‖ = a ^ n) (hg₂ : ‖(g.2 : ℂ)‖ = b ^ n) :
    weightedPairHeight r a (scaleComplexPair g v) = weightedPairHeight r a v + n := by
  have hn : a ^ n ≠ 0 := zpow_ne_zero _ (ne_of_gt ha)
  have hv : weightedPairSize r v ≠ 0 := ne_of_gt (weightedPairSize_pos v)
  have hl : Real.log a ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ha ha1
  simp only [weightedPairHeight, weightedPairSize_scale g v hb hbr n hg₁ hg₂,
    Real.log_mul hn hv, Real.log_zpow]
  field_simp
  ring

/-- Positive scales on the same side of one have a positive common weight. -/
theorem exists_positive_common_weight {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hside : (a < 1 ∧ b < 1) ∨ (1 < a ∧ 1 < b)) :
    ∃ r : ℝ, 0 < r ∧ b ^ r = a := by
  have hb1 : b ≠ 1 := by rcases hside with h | h <;> linarith [h.2]
  have hblog : Real.log b ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hb hb1
  refine ⟨Real.log a / Real.log b, ?_, ?_⟩
  · rcases hside with ⟨ha1,hb1⟩ | ⟨ha1,hb1⟩
    · exact div_pos_of_neg_of_neg (Real.log_neg ha ha1) (Real.log_neg hb hb1)
    · exact div_pos (Real.log_pos ha1) (Real.log_pos hb1)
  · rw [Real.rpow_def_of_pos hb]
    rw [mul_comm, div_mul_cancel₀ _ hblog, Real.exp_log ha]

end ComplexGeometry
