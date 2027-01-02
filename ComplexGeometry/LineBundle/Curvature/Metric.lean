module

public import ComplexGeometry.LineBundle.Pullback.Basic
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import ComplexGeometry.LineBundle.Curvature.Weight
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
public import ComplexGeometry.Curve.Sphere.LineBundle.Picard
public import ComplexGeometry.LineBundle.Curvature.Maximum
import ComplexGeometry.LineBundle.Picard.Pullback

/-!
# The fiber norm of a section pulled back to a curve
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

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ∞ Y]
variable {ι : Type} {L : LineCocycle E M ι} (a : Weight L)
  {φ : Y → M} (hφ : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ φ)
open InnerProductSpace

def metricValue (s : (L.pullback hφ).sections) (y : Y) : ℝ :=
  Real.exp (a.u (L.indexAt (φ y)) (φ y)) * ‖s.val y‖

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem metricValue_eq (s : (L.pullback hφ).sections) {i : ι} {y : Y}
    (hi : φ y ∈ L.domain i) :
    metricValue a hφ s y =
      Real.exp (a.u i (φ y)) * ‖(L.pullback hφ).coeff s.val i y‖ := by
  unfold metricValue
  rw [a.glue _ i _ (L.mem_domain (φ y)) hi,Real.exp_add,
    Real.exp_log (norm_pos_iff.mpr (L.factor_ne_zero (L.mem_domain (φ y)) hi)),mul_assoc]
  simp only [LineCocycle.coeff, norm_mul]
  rfl

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem metricValue_continuous (s : (L.pullback hφ).sections) :
    Continuous (metricValue a hφ s) := by
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  let i := L.indexAt (φ y)
  have hi : y ∈ (L.pullback hφ).domain i := L.mem_domain (φ y)
  have hc := (a.smooth i _ hi).continuousAt.comp (hφ.continuous.continuousAt (x:=y))
  have ht := (s.property i).continuousOn.continuousAt (((L.pullback hφ).domain i).isOpen.mem_nhds hi)
  apply (hc.rexp.mul ht.norm).congr_of_eventuallyEq
  filter_upwards [((L.pullback hφ).domain i).isOpen.mem_nhds hi] with x hx
  exact metricValue_eq a hφ s hx

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem metricValue_pos (s : (L.pullback hφ).sections) (y : Y) :
    0 < metricValue a hφ s y ↔ s.val y ≠ 0 := by
  rw [metricValue,mul_pos_iff_of_pos_left (Real.exp_pos _),norm_pos_iff]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem metric_log {z : ℂ} {ψ : ℂ → Y} (s : (L.pullback hφ).sections)
    (hs : s.val (ψ z) ≠ 0)
    (hψ : ∀ᶠ x in 𝓝 z, ContMDiffAt J J ∞ ψ x)
    {i : ι} (hi : φ (ψ z) ∈ L.domain i) :
    ∃ g : ℂ → ℝ, HarmonicAt g z ∧ ∀ᶠ y in 𝓝 z,
      Real.log (metricValue a hφ s (ψ y)) = a.u i (φ (ψ y)) + g y := by
  let w := (L.pullback hφ).coeff s.val i
  have h0 : w (ψ z) ≠ 0 := mt ((L.pullback hφ).coeff_eq_zero_iff s.val hi).mp hs
  have ht := (L.pullback hφ).domain i |>.isOpen.mem_nhds (x:=ψ z) hi
  have ha : AnalyticAt ℂ (w ∘ ψ) z := by
    apply DifferentiableOn.analyticAt (s:=interior {x | DifferentiableAt ℂ (w ∘ ψ) x})
    · exact fun x hx ↦ (show DifferentiableAt ℂ (w ∘ ψ) x from interior_subset hx).differentiableWithinAt
    · apply interior_mem_nhds.mpr
      filter_upwards [hψ,hψ.self_of_nhds.continuousAt.eventually ht] with x hx hix
      have hv := ((s.property i).contMDiffAt (((L.pullback hφ).domain i).isOpen.mem_nhds hix)).comp x hx
      exact (contMDiffAt_iff_contDiffAt.mp hv).differentiableAt (by simp)
  refine ⟨_,ha.harmonicAt_log_norm h0,?_⟩
  filter_upwards [hψ.self_of_nhds.continuousAt.eventually ht, ha.continuousAt.eventually_ne h0]
    with y hy hy'
  change (L.pullback hφ).coeff s.val i (ψ y) ≠ 0 at hy'
  rw [metricValue_eq a hφ s (i:=i) hy, Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr hy'),Real.log_exp]
  rfl

end ComplexGeometry.SurfaceAnalysis.Curvature
