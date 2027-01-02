module

public import ComplexGeometry.Analysis.Cauchy.DiscPrimitive
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import ComplexGeometry.Analysis.Cauchy.HolomorphicIntegral

/-!
# A local primitive in the first variable with joint holomorphic dependence
-/

@[expose] public noncomputable section

open Filter Function Set Metric MeasureTheory
open scoped ContDiff Topology Interval

namespace ComplexGeometry

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  {a : ℂ} {f : ℂ × D → ℂ} {U : Set D} {r : ℝ}

omit [NormedAddCommGroup D] [NormedSpace ℂ D] in
theorem hasDerivAt_discPrimitive {b : D}
    (hf : DifferentiableOn ℂ (fun z ↦ f (z,b)) (ball a r))
    {z : ℂ} (hz : z ∈ ball a r) :
    HasDerivAt (fun w ↦ discPrimitive a f (w,b)) (f (z,b)) z := by
  obtain ⟨g,hg⟩ := hf.isExactOn_ball
  refine ((hg z hz).sub_const (g a)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with u hu
  exact discPrimitive_eq_of_hasDerivAt hg hf.continuousOn hu

theorem differentiableAt_discPrimitive
    (hf : ∀ p ∈ ball a r ×ˢ U, ContDiffAt ℂ 1 f p)
    {p : ℂ × D} (hp : p ∈ ball a r ×ˢ U) (hU : IsOpen U) :
    DifferentiableAt ℂ (discPrimitive a f) p := by
  let F : (ℂ × D) × ℂ → ℂ := fun q ↦
    (q.1.1 - a) * f (a + q.2 * (q.1.1 - a),q.1.2)
  apply differentiableAt_integral_of_joint (F := F) ((isOpen_ball.prod hU).mem_nhds hp)
  intro q hq t ht
  obtain ⟨hz,hb⟩ := hq
  have h₁ := hf (a + t * (q.1-a),q.2) ⟨mem_ball_on_complex_segment hz ht,hb⟩
  have h₂ : ContDiff ℂ 1 (fun y : (ℂ × D) × ℂ ↦ (a + y.2 * (y.1.1-a),y.1.2)) := by
    fun_prop
  exact (contDiffAt_fst.fst.sub contDiffAt_const).mul
    (h₁.comp (q,(t : ℂ)) h₂.contDiffAt)

variable [FiniteDimensional ℂ D]

theorem eventually_discPrimitive {p : ℂ × D}
    (hf : ∀ᶠ y in 𝓝 p, ContDiffAt ℂ ∞ f y) :
    ∀ᶠ y in 𝓝 p, ContDiffAt ℂ ∞ (discPrimitive p.1 f) y ∧
      HasDerivAt (fun w ↦ discPrimitive p.1 f (w,y.2)) (f y) y.1 := by
  obtain ⟨s,U,hs,hs',hU,hU',hi⟩ := mem_nhds_prod_iff'.mp hf
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hs')
  have h₁ : ∀ y ∈ ball p.1 r ×ˢ U, ContDiffAt ℂ 1 f y :=
    fun y hy ↦ (show ContDiffAt ℂ ∞ f y from hi ⟨hsub hy.1,hy.2⟩).of_le (by simp)
  have h₂ : DifferentiableOn ℂ (discPrimitive p.1 f) (ball p.1 r ×ˢ U) :=
    fun _ hy ↦ (differentiableAt_discPrimitive h₁ hy hU).differentiableWithinAt
  have ho : IsOpen (ball p.1 r ×ˢ U) := isOpen_ball.prod hU
  filter_upwards [ho.mem_nhds (show p ∈ ball p.1 r ×ˢ U from ⟨mem_ball_self hr,hU'⟩)] with y hy
  refine ⟨(h₂.analyticAt_of_finiteDimensional (ho.mem_nhds hy)).contDiffAt,
    hasDerivAt_discPrimitive ?_ hy.1⟩
  intro w hw
  exact (((h₁ (w,y.2) ⟨hw,hy.2⟩).differentiableAt one_ne_zero).comp w
    (differentiableAt_id.prodMk (differentiableAt_const y.2))).differentiableWithinAt

end ComplexGeometry
