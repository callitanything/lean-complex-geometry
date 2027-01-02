module

public import ComplexGeometry.LineBundle.Curvature.Pullback
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import ComplexGeometry.LineBundle.Curvature.Closedness
public import ComplexGeometry.LineBundle.Section.Trivial
import ComplexGeometry.LineBundle.Curvature.Maximum
public import ComplexGeometry.LineBundle.Curvature.Metric
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.ReduceModChar
public import ComplexGeometry.Curve.Sphere.LineBundle.Picard
public import ComplexGeometry.LineBundle.Pullback.Basic

/-!
# Sections of flat restrictions
-/

@[expose] public noncomputable section

open TopologicalSpace ComplexGeometry Complex Filter Function Set TauCeti ContinuousAlternatingMap
open scoped Topology ContDiff Manifold TauCeti.ComplexManifold
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry.SurfaceAnalysis.Potentials
namespace ComplexGeometry.SurfaceAnalysis.Curvature
set_option maxHeartbeats 970000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "R" => 𝓘(ℝ,E)
local notation "C" => 𝓘(ℂ,E)
local notation "D" => 𝓘(ℝ,ℂ)
local notation "J" => 𝓘(ℂ)

open InnerProductSpace

variable [T2Space M]
variable {ι κ : Type} {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  (a : Weight L) (b : Weight K)
  {s t : ℝ} {u : M → ℝ}
  (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ u)
  (he : s • a.form.val + t • b.form.val + (2 : ℝ) • ddbarForm E u = 0)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ∞ Y]
  [CompactSpace Y] [ConnectedSpace Y]

include hu he in
theorem no_zero_section {φ : Y → M} (hφ : ContMDiff J C ∞ φ)
    (hs : s ≠ 0) (htr : (K.pullback hφ).IsTrivial)
    (p : (L.pullback hφ).sections) (hp : p ≠ 0) :
    ∀ y, p.val y ≠ 0 := by
  obtain ⟨k,hk⟩ := htr
  let f := fun y ↦ metricValue a hφ p y *
    Real.exp (s⁻¹ * (t * Real.log (metricValue b hφ k y) - u (φ y)))
  have kb : ∀ y, 0 < metricValue b hφ k y := fun y ↦
    (metricValue_pos b hφ k y).mpr (hk y)
  have hf : Continuous f := (metricValue_continuous a hφ p).mul
    (continuous_const.mul ((continuous_const.mul ((metricValue_continuous b hφ k).log
      (fun y ↦ (kb y).ne'))).sub (hu.continuous.comp hφ.continuous))).rexp
  have hf' : ∀ y, 0 < f y ↔ p.val y ≠ 0 := fun y ↦
    (mul_pos_iff_of_pos_right (Real.exp_pos _)).trans (metricValue_pos _ _ _ _)
  have hy : ∃ y, 0 < f y := by
    by_contra! hz
    exact hp (Subtype.ext (funext fun y ↦ not_not.mp (mt ((hf' y).mpr) (hz y).not_gt)))
  suffices ht : ∀ y, f y ≠ 0 by
    exact fun y heq ↦ ht y (by simp [f, metricValue, heq])
  refine never_zero_of_logs hf hy ?_
  intro ψ z hz hψ
  let i := L.indexAt (φ (ψ z))
  let j := K.indexAt (φ (ψ z))
  have hi : φ (ψ z) ∈ L.domain i := L.mem_domain _
  have hj : φ (ψ z) ∈ K.domain j := K.mem_domain _
  obtain ⟨g,hg,hg'⟩ := metric_log a hφ p ((hf' _).mp hz) hψ hi
  obtain ⟨w,hw,hw'⟩ := metric_log b hφ k (hk _) hψ hj
  have hv := flat_on_curve a b hu he (φ:=φ ∘ ψ) (z:=z)
    (hψ.mono fun x hx ↦ (hφ _).comp x hx) hi hj
  refine ⟨_,hg.add (((hw.const_smul (c:=t)).add hv).const_smul (c:=s⁻¹)),?_⟩
  filter_upwards [hg',hw',hf.continuousAt.comp hψ.self_of_nhds.continuousAt |>.eventually
    (lt_mem_nhds hz)] with y ha hb hy
  change 0 < f (ψ y) at hy
  have ha' := (metricValue_pos a hφ p _).mpr ((hf' _).mp hy)
  rw [← Real.exp_log hy]
  apply congrArg Real.exp
  simp only [f, Real.log_mul ha'.ne' (Real.exp_ne_zero _),ha,hb,Real.log_exp, Pi.add_apply,
    Pi.neg_apply,Pi.smul_apply,smul_eq_mul,comp_apply]
  field_simp
  ring

end ComplexGeometry.SurfaceAnalysis.Curvature
