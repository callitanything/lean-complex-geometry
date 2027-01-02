module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import ComplexGeometry.LineBundle.Curvature.Harmonic

/-!
# A maximum principle for exponentials of harmonic functions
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

open InnerProductSpace
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ∞ Y]

theorem locally_const_at_top {z : ℂ} {g : ℂ → ℝ} (hg : HarmonicAt g z)
    (hf : IsLocalMax (fun y ↦ Real.exp (g y)) z) :
    ∀ᶠ y in 𝓝 z, Real.exp (g y) = Real.exp (g z) := by
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp hg.eventually
  obtain ⟨F,hF,h⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (z:=z) (R:=r)
    (f:=g) (fun y hy ↦ hs hy)
  have he : ∀ᶠ y in 𝓝 z, ‖Complex.exp (F y)‖ = Real.exp (g y) := by
    filter_upwards [Metric.ball_mem_nhds z hr] with y hy
    exact (Complex.norm_exp _).trans (congrArg Real.exp (h hy))
  have hd : ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ (fun x ↦ Complex.exp (F x)) y := by
    filter_upwards [Metric.ball_mem_nhds z hr] with y hy using (hF y hy).cexp.differentiableAt
  have hx : IsLocalMax (norm ∘ fun y ↦ Complex.exp (F y)) z := by
    filter_upwards [he,show ∀ᶠ y in 𝓝 z, Real.exp (g y) ≤ Real.exp (g z) from hf]
      with y hy hw
    simpa only [Function.comp_apply,hy,he.self_of_nhds] using hw
  filter_upwards [he,Complex.norm_eventually_eq_of_isLocalMax hd hx]
    with y hy hw using hy.symm.trans (hw.trans he.self_of_nhds)

theorem never_zero_of_logs [CompactSpace Y] [ConnectedSpace Y] {f : Y → ℝ}
    (hf : Continuous f) (hp : ∃ p, 0 < f p)
    (hl : ∀ (φ : ℂ → Y) (z : ℂ), 0 < f (φ z) →
      (∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ φ y) →
      ∃ g : ℂ → ℝ, HarmonicAt g z ∧ ∀ᶠ y in 𝓝 z, f (φ y) = Real.exp (g y)) :
    ∀ y, f y ≠ 0 := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuousOn
  have hpos := lt_of_lt_of_le hp (hx (mem_univ p))
  let A := {y | f y = f x}
  have hA : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    change f y = f x at hy
    let e := chartAt ℂ y
    let z := e y
    have hz : e.symm z = y := e.left_inv (mem_chart_source ℂ y)
    have hn : ∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ e.symm w := by
      filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source ℂ y))] with w hw
      exact contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y) hw
    obtain ⟨g,hg,he⟩ := hl e.symm z (by rwa [hz,hy]) hn
    have ht : IsLocalMax (fun w ↦ Real.exp (g w)) z := by
      filter_upwards [he] with w hw
      change Real.exp (g w) ≤ Real.exp (g z)
      rw [←hw,←he.self_of_nhds,hz,hy]
      exact hx (mem_univ _)
    have hc : ContinuousAt e y := e.continuousAt (mem_chart_source ℂ y)
    filter_upwards [hc.eventually he,hc.eventually (locally_const_at_top hg ht),
      e.open_source.mem_nhds (mem_chart_source ℂ y)] with a ha hb hc'
    change f a = f x
    rw [e.left_inv hc'] at ha
    exact ha.trans (hb.trans (he.self_of_nhds.symm.trans (by rw [hz,hy])))
  have hU : A = univ :=
    IsClopen.eq_univ ⟨isClosed_eq hf continuous_const,hA⟩ ⟨x,rfl⟩
  intro y
  have hy : f y = f x := show y ∈ A from hU.symm ▸ mem_univ y
  exact ne_of_eq_of_ne hy hpos.ne'

end ComplexGeometry.SurfaceAnalysis.Curvature
