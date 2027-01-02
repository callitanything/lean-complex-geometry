module

import ComplexGeometry.Manifold.Function.HolomorphicLog
public import Mathlib.Analysis.Analytic.Order
public import ComplexGeometry.Topology.Winding.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Topology.Winding.Exponential

/-!
# Winding around an isolated zero

Positive real radii and the counterclockwise exponential convention
fix the sign. The nonvanishing factor of the analytic germ has a
single logarithm on a small neighborhood of the center.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.Singular.Winding

open unitInterval ANNS.LineClass Metric

/-- The circle of radius `r` centered at `c`. -/
def roundMap (c : ℂ) (r : ℝ) : C(Circle, ℂ) :=
  ⟨fun z ↦ c + r * z.val, by
    exact continuous_const.add (continuous_const.mul continuous_subtypeVal)
  ⟩

theorem dist_roundMap (c : ℂ) {r : ℝ} (hr : 0 < r) (z : Circle) :
    dist (roundMap c r z) c = r := by
  change dist (c + (r : ℂ) * z.val) c = r
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul]
  simp [Real.norm_eq_abs, abs_of_pos hr]

theorem eventually_roundMap {c : ℂ} {P : ℂ → Prop} (h : ∀ᶠ x in 𝓝 c, P x) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z : Circle, P (roundMap c r z) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h
  have hh : ∀ᶠ r : ℝ in 𝓝 0, r < ε := eventually_lt_nhds hε
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hpos z
  apply hball
  rw [Metric.mem_ball, dist_roundMap c hpos z]
  exact hr

theorem exists_exp_factor {f : ℂ → ℂ} {c : ℂ} (ha : AnalyticAt ℂ f c)
    (ht : analyticOrderAt f c ≠ ⊤) :
    ∃ (D : Set ℂ) (g : ℂ → ℂ), IsOpen D ∧ c ∈ D ∧ ContinuousOn g D ∧
      ∀ x ∈ D, f x = (x - c) ^ analyticOrderNatAt f c * (Exp (g x)).val := by
  obtain ⟨q, hq, hq0, heq⟩ := ha.analyticOrderAt_ne_top.mp ht
  have hqn : ∀ᶠ x in 𝓝 c, q x ≠ 0 := hq.continuousAt.eventually_ne hq0
  obtain ⟨V, hV, hVopen, hcV⟩ := _root_.mem_nhds_iff.mp ((heq.and hqn).and hq.eventually_analyticAt)
  have hcont : ContinuousOn q V := fun x hx ↦ ((hV hx).2.continuousAt).continuousWithinAt
  obtain ⟨D, g, hcD, hDV, hg, hgexp⟩ := exists_local_exp_lift hVopen hcont
    (fun x hx ↦ (hV hx).1.2) hcV
  refine ⟨D, g, D.isOpen, hcD, hg, ?_⟩
  intro x hx
  rw [(hV (hDV hx)).1.1]
  change (x - c) ^ analyticOrderNatAt f c * q x = _
  rw [← hgexp x hx]

theorem turn_roundMap_of_exp {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (n : ℕ) (g : Circle → ℂ) (hg : Continuous g)
    (he : ∀ z : Circle, f (roundMap c r z) =
      (roundMap c r z - c) ^ n * (Exp (g z)).val) :
    turn (fun t : I ↦ f (roundMap c r (Circle.exp (2 * Real.pi * t)))) = n := by
  let a : I → ℝ := fun t ↦ 2 * Real.pi * t
  let z : I → Circle := fun t ↦ Circle.exp (a t)
  let L : I → ℂ := fun t ↦ (n : ℂ) * ((Real.log r : ℂ) + (a t : ℂ) * Complex.I) / period + g (z t)
  have ha : Continuous a := continuous_const.mul continuous_subtypeVal
  have hz : Continuous z := Circle.exp.continuous.comp ha
  have hL : Continuous L := by
    exact (((continuous_const.mul (continuous_const.add
      ((Complex.continuous_ofReal.comp ha).mul continuous_const))).div_const _).add (hg.comp hz))
  have hcircle (t : I) : roundMap c r (z t) - c =
      Complex.exp ((Real.log r : ℂ) + (a t : ℂ) * Complex.I) := by
    change (c + (r : ℂ) * (z t).val) - c = _
    rw [add_sub_cancel_left, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
    rfl
  have hExp (t : I) : (Exp (L t)).val = f (roundMap c r (z t)) := by
    rw [he (z t), hcircle]
    change Complex.exp (L t * period) = _
    have hLval : L t * period = (n : ℂ) * ((Real.log r : ℂ) + (a t : ℂ) * Complex.I) + g (z t) * period := by
      simp only [L, add_mul, div_mul_cancel₀ _ period_ne]
    rw [hLval, Complex.exp_add, Complex.exp_natCast_mul]
    rfl
  apply (Int.cast_injective : Function.Injective (fun k : ℤ ↦ (k : ℂ)))
  rw [cast_turn hL hExp]
  have hzloop : z 1 = z 0 := by
    apply Subtype.ext
    simp [z, a, Circle.coe_exp, Complex.exp_two_pi_mul_I]
  have hend : f (roundMap c r (z 1)) = f (roundMap c r (z 0)) := by rw [hzloop]
  rw [hend]
  simp only [L, a, z, hzloop]
  simp
  have hp : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = period := by simp [period]
  rw [← hp]
  field_simp
  push_cast
  ring

theorem eventually_turn_eq_order {f : ℂ → ℂ} {c : ℂ} (ha : AnalyticAt ℂ f c)
    (ht : analyticOrderAt f c ≠ ⊤) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Continuous (f ∘ roundMap c r) ∧
      (∀ z : Circle, f (roundMap c r z) ≠ 0) ∧
      turn (fun t : I ↦ f (roundMap c r (Circle.exp (2 * Real.pi * t)))) =
        analyticOrderNatAt f c := by
  obtain ⟨D, g, hD, hcD, hg, he⟩ := exists_exp_factor ha ht
  have hneigh : D ∈ 𝓝 c := hD.mem_nhds hcD
  filter_upwards [eventually_roundMap hneigh, self_mem_nhdsWithin] with r hmem hr
  have hg' : Continuous (g ∘ roundMap c r) := hg.comp_continuous (roundMap c r).continuous hmem
  have he' (z : Circle) := he (roundMap c r z) (hmem z)
  have hf' : (f ∘ roundMap c r) = fun z : Circle ↦
      (roundMap c r z - c) ^ analyticOrderNatAt f c * (Exp (g (roundMap c r z))).val := by
    funext z
    exact he' z
  refine ⟨?_, ?_, turn_roundMap_of_exp hr _ (g ∘ roundMap c r) hg' he'⟩
  · rw [hf']
    have hc : Continuous (fun z : Circle ↦ roundMap c r z - c) := (roundMap c r).continuous.sub continuous_const
    have hexp : Continuous (fun z : Circle ↦ (Exp (g (roundMap c r z))).val) := by
      exact Complex.continuous_exp.comp (hg'.mul continuous_const)
    exact (hc.pow _).mul hexp
  · intro z
    rw [he' z]
    apply mul_ne_zero
    · apply pow_ne_zero
      apply sub_ne_zero.mpr
      intro h
      have hd := dist_roundMap c hr z
      rw [h, dist_self] at hd
      exact (ne_of_gt hr) hd.symm
    · exact Units.ne_zero _

end ComplexGeometry.Singular.Winding
