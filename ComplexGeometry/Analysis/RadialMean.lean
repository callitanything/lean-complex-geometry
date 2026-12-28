module

public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Holomorphic mean value with a radial kernel
-/

public section

open Function Metric MeasureTheory

namespace ComplexGeometry

private theorem angular_mean (f : ℂ → ℂ) (hf : Continuous f) (z : ℂ) {r ρ : ℝ}
    (hr : ρ < r) (hρ : 0 ≤ ρ) (hd : DifferentiableOn ℂ f (ball z r)) :
    (∫ θ in -Real.pi..Real.pi, f (z - Complex.polarCoord.symm (ρ, θ))) =
      (2 * Real.pi) • f z := by
  have hdiff : ∀ w ∈ ball z |(-ρ)| \ (∅ : Set ℂ), DifferentiableAt ℂ f w := by
    intro w hw
    have hw' : w ∈ ball z r := by
      simp only [Set.mem_sdiff, Set.mem_empty_iff_false, not_false_eq_true, and_true,
        abs_neg, abs_of_nonneg hρ, mem_ball] at hw
      exact mem_ball.mpr (lt_trans hw hr)
    exact (hd w hw').differentiableAt (isOpen_ball.mem_nhds hw')
  have havg := circleAverage_of_differentiable_on_off_countable (Set.countable_empty :
      (∅ : Set ℂ).Countable) hf.continuousOn hdiff
  have hs := (Real.circleAverage_eq_integral_add (f := f) (c := z) (R := -ρ) (-Real.pi))
  rw [intervalIntegral.integral_comp_add_right (fun θ ↦ f (circleMap z (-ρ) θ)) (-Real.pi)] at hs
  have ha : 2 * Real.pi + -Real.pi = Real.pi := by ring
  rw [zero_add, ha] at hs
  rw [havg] at hs
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hh : (∫ θ in -Real.pi..Real.pi, f (circleMap z (-ρ) θ)) =
      (2 * Real.pi) • f z := by
    apply (inv_smul_eq_iff₀ hπ).mp
    exact hs.symm
  convert hh using 1
  apply intervalIntegral.integral_congr
  intro θ _
  simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I, sub_eq_add_neg,
    mul_add, add_comm]

theorem integral_radial_holomorphic (K : ℂ → ℝ) {r : ℝ}
    (hk : Continuous K) (hs : support K ⊆ ball 0 r)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → K x = K y)
    (f : ℂ → ℂ) (hf : Continuous f) (z : ℂ) (hd : DifferentiableOn ℂ f (ball z r)) :
    (∫ t : ℂ, K t • f (z - t)) = (∫ t : ℂ, K t) • f z := by
  classical
  let g : ℂ → ℂ := fun t ↦ K t • (f (z - t) - f z)
  have hKc : HasCompactSupport K :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r)
      (hs.trans ball_subset_closedBall)
  have hI : Integrable (fun t ↦ K t • f (z - t)) :=
    (hk.smul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      hKc.smul_right
  have hJ : Integrable (fun t ↦ K t • f z) :=
    (hk.smul continuous_const).integrable_of_hasCompactSupport hKc.smul_right
  have hzero : (∫ t, g t) = 0 := by
    let H : ℝ × ℝ → ℂ := fun p ↦ p.1 • g (Complex.polarCoord.symm p)
    have hp : Continuous (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
      simp_rw [Complex.polarCoord_symm_apply]
      fun_prop
    have hH : Continuous H := by
      dsimp [H, g]
      fun_prop
    let S := Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi
    let T := Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi
    have hS : S ⊆ T := by
      intro p hp'
      exact ⟨hp'.1.1, hp'.2⟩
    have hbound : ∀ p ∈ T \ S, H p = 0 := by
      intro p hp'
      have hp0 : 0 < p.1 := hp'.1.1
      have hpr : r ≤ p.1 := by
        by_contra hn
        apply hp'.2
        exact ⟨⟨hp0, lt_of_not_ge hn⟩, hp'.1.2⟩
      have hnot : Complex.polarCoord.symm p ∉ support K := by
        intro hm
        have hm' := hs hm
        rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp0] at hm'
        exact (not_lt_of_ge hpr) hm'
      have hk0 : K (Complex.polarCoord.symm p) = 0 := notMem_support.mp hnot
      change p.1 • (K (Complex.polarCoord.symm p) • _) = 0
      rw [hk0]
      simp
    have hH_int : IntegrableOn H S (volume.prod volume) := by
      have hcompact : IsCompact (Set.Icc (0 : ℝ) r ×ˢ Set.Icc (-Real.pi) Real.pi) :=
        isCompact_Icc.prod isCompact_Icc
      have hi := hH.continuousOn.integrableOn_compact (μ := volume) hcompact
      rw [Measure.volume_eq_prod] at hi
      apply hi.mono_set
      intro p hp'
      exact ⟨⟨hp'.1.1.le, hp'.1.2.le⟩, ⟨hp'.2.1.le, hp'.2.2.le⟩⟩
    calc
      ∫ t, g t = ∫ p in T, H p := by
        rw [← Complex.integral_comp_polarCoord_symm g, polarCoord_target]
      _ = ∫ p in S, H p :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (measurableSet_Ioi.prod measurableSet_Ioo) hS hbound
      _ = ∫ ρ in Set.Ioo (0 : ℝ) r, ∫ θ in Set.Ioo (-Real.pi) Real.pi, H (ρ, θ) :=
        setIntegral_prod H hH_int
      _ = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro ρ hρ
        have hm := angular_mean f hf z hρ.2 hρ.1.le hd
        have hcont : Continuous (fun θ : ℝ ↦ f (z - Complex.polarCoord.symm (ρ, θ))) := by
          apply hf.comp
          apply continuous_const.sub
          exact hp.comp (continuous_const.prodMk continuous_id)
        have hdif : (∫ θ in Set.Ioo (-Real.pi) Real.pi,
            (f (z - Complex.polarCoord.symm (ρ, θ)) - f z)) = 0 := by
          rw [← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
          rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
            (intervalIntegrable_const)]
          rw [hm, intervalIntegral.integral_const]
          have he : Real.pi - -Real.pi = 2 * Real.pi := by ring
          rw [he, sub_self]
        calc
          _ = ∫ θ in Set.Ioo (-Real.pi) Real.pi,
              (ρ * K (ρ : ℂ)) • (f (z - Complex.polarCoord.symm (ρ, θ)) - f z) := by
            apply setIntegral_congr_fun measurableSet_Ioo
            intro θ hθ
            have hkρ : K (Complex.polarCoord.symm (ρ, θ)) = K (ρ : ℂ) := by
              apply hrad
              simp [abs_of_pos hρ.1]
            change ρ • (K (Complex.polarCoord.symm (ρ, θ)) • _) = _
            rw [hkρ, smul_smul]
          _ = (ρ * K (ρ : ℂ)) • ∫ θ in Set.Ioo (-Real.pi) Real.pi,
              (f (z - Complex.polarCoord.symm (ρ, θ)) - f z) := by rw [integral_smul]
          _ = 0 := by rw [hdif, smul_zero]
  have hh : (∫ t, g t) = (∫ t, K t • f (z - t)) - (∫ t, K t • f z) := by
    simp only [g, smul_sub, integral_sub hI hJ]
  rw [hh, sub_eq_zero] at hzero
  simpa only [integral_smul_const] using hzero

end ComplexGeometry
