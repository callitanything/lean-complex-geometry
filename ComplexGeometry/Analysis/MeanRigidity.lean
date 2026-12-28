module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The maximum principle for a positive averaging kernel
-/

public section

open Function Metric MeasureTheory

namespace ComplexGeometry

theorem constant_of_mean_difference (K : ℂ → ℝ) {r : ℝ} (hr : 0 < r)
    (hk : Continuous K) (hs : support K = ball 0 r)
    (hn : ∀ t, 0 ≤ K t) (hi : (∫ t : ℂ, K t) = 1)
    (f : ℂ → ℝ) (hf : Continuous f) (he : ∃ a b, ∀ z, f a ≤ f z ∧ f z ≤ f b)
    (c : ℝ) (hc : ∀ z, f z - (∫ t : ℂ, K t * f (z - t)) = c) :
    ∀ z, f z = f 0 := by
  classical
  obtain ⟨a, b, hab⟩ := he
  have hcompact : HasCompactSupport K := by
    unfold HasCompactSupport tsupport
    apply (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset isClosed_closure
    rw [hs]
    exact closure_minimal ball_subset_closedBall isClosed_closedBall
  have hKi : Integrable K := hk.integrable_of_hasCompactSupport hcompact
  have hprod (z : ℂ) : Integrable (fun t => K t * f (z - t)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · fun_prop
    · exact hcompact.mul_right
  have hupper (z : ℂ) :
      (∫ t : ℂ, K t * (f b - f (z - t))) = f b - ∫ t : ℂ, K t * f (z - t) := by
    simp_rw [mul_sub]
    rw [integral_sub (hKi.mul_const _) (hprod z), integral_mul_const, hi, one_mul]
  have hlower (z : ℂ) :
      (∫ t : ℂ, K t * (f (z - t) - f a)) = (∫ t : ℂ, K t * f (z - t)) - f a := by
    simp_rw [mul_sub]
    rw [integral_sub (hprod z) (hKi.mul_const _), integral_mul_const, hi, one_mul]
  have hc0 : c = 0 := by
    have hb := integral_nonneg (μ := volume) (fun t : ℂ => mul_nonneg (hn t) (sub_nonneg.mpr (hab (b - t)).2))
    rw [hupper] at hb
    have ha := integral_nonneg (μ := volume) (fun t : ℂ => mul_nonneg (hn t) (sub_nonneg.mpr (hab (a - t)).1))
    rw [hlower] at ha
    have hcb := hc b
    have hca := hc a
    linarith
  let U : Set ℂ := {z | f z = f b}
  have hclosed : IsClosed U := isClosed_eq hf continuous_const
  have hlocal (z : ℂ) (hz : z ∈ U) (t : ℂ) (ht : t ∈ ball 0 r) : f (z - t) = f b := by
    have hnonneg : 0 ≤ fun t : ℂ => K t * (f b - f (z - t)) :=
      fun t => mul_nonneg (hn t) (sub_nonneg.mpr (hab (z - t)).2)
    have hcont : Continuous (fun t : ℂ => K t * (f b - f (z - t))) := by fun_prop
    have hint : Integrable (fun t : ℂ => K t * (f b - f (z - t))) :=
      hcont.integrable_of_hasCompactSupport hcompact.mul_right
    have hzint : (∫ t : ℂ, K t * (f b - f (z - t))) = 0 := by
      rw [hupper]
      have hc' := hc z
      change f z = f b at hz
      rw [hz, hc0] at hc'
      exact hc'
    have hae := (integral_eq_zero_iff_of_nonneg hnonneg hint).mp hzint
    have hall := MeasureTheory.Measure.eq_of_ae_eq (μ := volume) hae hcont continuous_const
    have hval := congrFun hall t
    have hK : K t ≠ 0 := by
      have ht' : t ∈ support K := hs.symm ▸ ht
      exact ht'
    have : f b - f (z - t) = 0 := (mul_eq_zero.mp hval).resolve_left hK
    linarith
  have hopen : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    apply Filter.mem_of_superset (Metric.ball_mem_nhds z hr)
    intro w hw
    change f w = f b
    have ht : z - w ∈ ball (0 : ℂ) r := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hw
    have hh := hlocal z hz (z - w) ht
    simpa using hh
  have hU : U = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨b, rfl⟩
  intro z
  have hz : f z = f b := by
    have hh : z ∈ U := by rw [hU]; trivial
    exact hh
  have h0 : f 0 = f b := by
    have hh : (0 : ℂ) ∈ U := by rw [hU]; trivial
    exact hh
  exact hz.trans h0.symm

end ComplexGeometry
