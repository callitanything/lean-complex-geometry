module

public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Geometry.Manifold.Complex.DdbarForm.Basic
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
public import ComplexGeometry.Surface.Period.Pointwise.ExceptionalPairings

/-!
# Harmonic weights and local holomorphic factors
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
open scoped Laplacian
omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem harmonic_of_zero {φ : ℂ → M} {u : M → ℝ} {z : ℂ}
    (hφ : ∀ᶠ y in 𝓝 z, ContMDiffAt J C ∞ φ y)
    (hu : ∀ᶠ x in 𝓝 (φ z), ContMDiffAt R 𝓘(ℝ) ∞ u x)
    (he : ∀ᶠ x in 𝓝 (φ z), ddbarForm E u x = 0) : HarmonicAt (u ∘ φ) z := by
  have hc := hφ.self_of_nhds.continuousAt
  constructor
  · have h := hu.self_of_nhds.comp z (contMDiffAt_real hφ.self_of_nhds)
    exact (contMDiffAt_iff_contDiffAt.mp h).of_le (by simp)
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  filter_upwards [hφ,hc.eventually hu,hc.eventually he] with y hy ha hb
  have hr := ha.of_le (m:=2) (by simp)
  let w : E := mfderiv J C φ y (1 : ℂ)
  have hz := mk_ddbarForm_apply_eq_two_mul_manifoldLeviForm hr w w
  rw [hb] at hz
  have hl : manifoldLeviForm ℂ (u ∘ φ) y 1 1 = 0 := by
    rw [manifoldLeviForm_comp_apply hr (hy.of_le (m:=2) (by simp))]
    change manifoldLeviForm E u (φ y) w w = 0
    have ht : (2 : ℂ) * manifoldLeviForm E u (φ y) w w = 0 := hz.symm
    exact (mul_eq_zero.mp ht).resolve_left (by norm_num)
  rw [manifoldLeviForm_eq_leviForm] at hl
  have hx := congrArg Complex.re hl
  simp only [re_leviForm_apply, smul_eq_mul, mul_one, zero_re] at hx
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Pi.zero_apply] using (div_eq_zero_iff.mp hx).resolve_right (by norm_num)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem holomorphic_factor {φ : ℂ → M} {u : M → ℝ} {z : ℂ}
    (hφ : ∀ᶠ y in 𝓝 z, ContMDiffAt J C ∞ φ y)
    (hu : ∀ᶠ x in 𝓝 (φ z), ContMDiffAt R 𝓘(ℝ) ∞ u x)
    (he : ∀ᶠ x in 𝓝 (φ z), ddbarForm E u x = 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧ ∀ᶠ y in 𝓝 z, ‖G y‖ = Real.exp (u (φ y)) := by
  have ha := harmonic_of_zero hφ hu he
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp ha.eventually
  obtain ⟨F,hF,hf⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (f:=u ∘ φ) (z:=z) («R»:=r) (fun y hy ↦ hs hy)
  refine ⟨fun y ↦ Complex.exp (F y),(hF z (Metric.mem_ball_self hr)).cexp,?_⟩
  filter_upwards [Metric.ball_mem_nhds z hr] with y hy
  rw [Complex.norm_exp]
  exact congrArg Real.exp (hf hy)

end ComplexGeometry.SurfaceAnalysis.Curvature
