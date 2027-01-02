module

import ComplexGeometry.Surface.Blowup.Canonical.Modification
public import ComplexGeometry.Surface.Blowup.Canonical.Determinant
public import ComplexGeometry.LineBundle.Canonical.Jacobian
public import ComplexGeometry.Surface.Blowup.PointBlowupManifold

/-!
# The Jacobian in the preferred charts over the center
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
variable [T2Space X] [IsManifold 𝓘(ℂ, E) ∞ X]
variable [FiniteDimensional ℂ E]

omit [IsManifold 𝓘(ℂ, E) ∞ X] [FiniteDimensional ℂ E] in
theorem chart_blowdown {q : RiemannSphere} {v : E}
    (hv : v ∈ (chartAt E (exceptional e a q)).target) :
    chartAt E a (blowdown e a ((chartAt E (exceptional e a q)).symm v)) =
      e.symm (model (index q) (e v)) + chartAt E a a := by
  rw [chartAt_exceptional] at hv ⊢
  have hm : model (index q) (e v) ∈ (centeredChart e a).target :=
    (patch_inr_target e a).mp hv
  rw [patch_inr_symm, blowdown, base_coord_symm, centeredChart_symm_apply]
  exact (chartAt E a).right_inv hm

omit [IsManifold 𝓘(ℂ, E) ∞ X] [FiniteDimensional ℂ E] in
theorem mapJacobian_exceptional {q : RiemannSphere} {p : PointBlowup e a}
    (hp : p ∈ (chartAt E (exceptional e a q)).source) :
    mapJacobian E (blowdown e a) (exceptional e a q) a p =
      signedAxis (index q) (e (chartAt E (exceptional e a q) p)) := by
  let c := chartAt E (exceptional e a q)
  have h : chartAt E a ∘ blowdown e a ∘ c.symm =ᶠ[𝓝 (c p)]
      (fun v ↦ e.symm (model (index q) (e v)) + chartAt E a a) := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hp)] with v hv
    exact chart_blowdown e a hv
  change jacobian _ (c p) = _
  rw [← jacobian_model_translate e _ (chartAt E a a) (c p)]
  unfold jacobian
  rw [h.fderiv_eq]

theorem jacobianHom_zero_exceptional (q : RiemannSphere) :
    (jacobianHom (contMDiff_blowdown e a)).val (exceptional e a q) = 0 := by
  change mapJacobian E (blowdown e a) (exceptional e a q) a (exceptional e a q) = 0
  rw [mapJacobian_exceptional e a (mem_chart_source E _), signedAxis_eq_zero,
    chartAt_exceptional, patch_inr_apply, e.apply_symm_apply]
  change axis (index q) (centeredChart e a a) = 0
  simp [axis]

theorem jacobianHom_zero_iff (p : PointBlowup e a) :
    (jacobianHom (contMDiff_blowdown e a)).val p = 0 ↔ p ∈ range (exceptional e a) := by
  constructor
  · intro h
    rw [range_exceptional]
    by_contra hn
    exact mapJacobian_ne_zero (isLocalDiffeomorphAt_blowdown e a hn)
      (mem_chart_source E p) (mem_chart_source E p.base) h
  · rintro ⟨q,rfl⟩
    exact jacobianHom_zero_exceptional e a q

end PointBlowup

end ComplexGeometry
