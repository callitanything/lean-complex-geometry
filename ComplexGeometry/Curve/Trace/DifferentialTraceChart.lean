module

public import ComplexGeometry.Curve.Canonical.OneFormCoordinates
public import ComplexGeometry.Manifold.Chart.ChartDifferential

/-!
# Change of coordinates for a coefficient divided by the derivative
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti.RiemannSurface

variable {D B : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {q : D → B} {b : B}
variable {c : OpenPartialHomeomorph D ℂ} {x : D} {d : ℂ}

omit [IsManifold 𝓘(ℂ) ∞ D] [IsManifold 𝓘(ℂ) ∞ B] in
theorem hasDerivAt_preferred_curve_map (hq : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ q x) :
    HasDerivAt (chartAt ℂ (q x) ∘ q ∘ (chartAt ℂ x).symm)
      (modelDifferential ℂ ℂ q x 1) (chartAt ℂ x x) := by
  have h := (hq.mdifferentiableAt (by simp)).hasMFDerivAt.2
  rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h
  exact h.hasDerivAt

theorem curve_derivative_change (hq : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ q x)
    (hc : c ∈ maximalAtlas 𝓘(ℂ) 1 D) (hx : x ∈ c.source)
    (hb : q x ∈ (chartAt ℂ b).source)
    (hd : HasDerivAt (chartAt ℂ b ∘ q ∘ c.symm) d (c x)) :
    modelDifferential ℂ ℂ q x 1 * deriv (chartAt ℂ x ∘ c.symm) (c x) =
      transition ℂ (q x) b (q x) * d := by
  have ha := TauCeti.analyticAt_symm_trans hc (chart_mem_maximalAtlas x) hx (mem_chart_source ℂ x)
  have ha' := TauCeti.analyticAt_symm_trans (chart_mem_maximalAtlas b)
    (chart_mem_maximalAtlas (q x)) hb (mem_chart_source ℂ _)
  have h₁ := (hasDerivAt_preferred_curve_map hq).comp_of_eq (c x)
    ha.differentiableAt.hasDerivAt (by rw [comp_apply, c.left_inv hx])
  have h₂ := ha'.differentiableAt.hasDerivAt.comp_of_eq (c x) hd
    (by simp only [comp_apply, c.left_inv hx])
  rw [transition_curve]
  apply HasDerivAt.unique h₁
  apply h₂.congr_of_eventuallyEq
  have hu := (c.continuousAt_symm (c.map_source hx)).tendsto
  rw [c.left_inv hx] at hu
  filter_upwards [hu.eventually ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)),
    hu.eventually (hq.continuousAt.eventually ((chartAt ℂ b).open_source.mem_nhds hb))] with z hz hz'
  simp only [comp_apply, (chartAt ℂ x).left_inv hz, (chartAt ℂ b).left_inv hz']

theorem trace_coefficient_change (hq : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ q x)
    (hc : c ∈ maximalAtlas 𝓘(ℂ) 1 D) (hx : x ∈ c.source)
    (hb : q x ∈ (chartAt ℂ b).source)
    (hd : HasDerivAt (chartAt ℂ b ∘ q ∘ c.symm) d (c x)) (η : (canonicalLine ℂ D).sections) :
    transition ℂ (q x) b (q x) * (η.val x / modelDifferential ℂ ℂ q x 1) =
      ((oneFormCoefficients D).symm η.val).coeff c (c x) / d := by
  have h₁ := curve_derivative_change hq hc hx hb hd
  have h₂ := ((oneFormCoefficients D).symm η.val).coeff_eq_coeff_mul_deriv
    (chart_mem_maximalAtlas x) hc (mem_chart_source ℂ x) hx
  rw [← oneFormCoefficients_apply, LinearEquiv.apply_symm_apply] at h₂
  have hn := TauCeti.deriv_symm_trans_ne_zero hc (chart_mem_maximalAtlas x)
    hx (mem_chart_source ℂ x)
  have htr := transition_ne_zero (mem_chart_source ℂ (q x)) hb
  rw [h₂, ← mul_div_mul_right (η.val x) (modelDifferential ℂ ℂ q x 1) hn, h₁]
  rw [← mul_div_assoc, mul_div_mul_left _ _ htr]

end ComplexGeometry
