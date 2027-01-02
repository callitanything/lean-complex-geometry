module

import ComplexGeometry.Surface.Intersection.Equation.WedgeComposition
public import ComplexGeometry.Surface.Intersection.Equation.WedgeForm
import ComplexGeometry.Manifold.Derivative.LinearDeterminant
import ComplexGeometry.Manifold.Germ.AnalyticChart

/-!
# Preservation of the triangular form under changes of coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {k : Basis (Fin 2) ℂ E} {x : M} {m : ℕ} {f : M → ℂ}
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {p : X → M} {a y : X}
variable [FiniteDimensional ℂ E]

theorem HasWedgeForm.sub_const (h : HasWedgeForm k f x m) (c : ℂ) :
    HasWedgeForm k (fun y ↦ f y - c) x m := by
  obtain ⟨hf,z,w,g,A,B,C,hq,hz,hw,hg,hg₀,hm,hA,hB,hC,hB₀,hC₀,hj⟩ := h
  have hz' : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ z x :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).contMDiff.contMDiffAt.comp _ hq.contMDiffAt
  have hw' : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ w x :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).contMDiff.contMDiffAt.comp _ hq.contMDiffAt
  refine ⟨hf.sub contMDiffAt_const,z,w,g,A,B,C,hq,hz,hw,hg,hg₀,hm,hA,hB,hC,hB₀,hC₀,?_⟩
  have hs {r : M → ℂ} (hr : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ r x) :
      chartWedge k (fun y ↦ f y - c) r x =ᶠ[𝓝 x] chartWedge k f r x := by
    simpa only [sub_zero] using chartWedge_sub_const k hf hr c 0
  filter_upwards [hj,hs hz',hs hw'] with y hy h₁ h₂
  rw [h₁,h₂]
  exact hy

theorem HasWedgeForm.comp (h : HasWedgeForm k f (p a) m)
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p)
    (hd : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p a) :
    HasWedgeForm k (f ∘ p) a m := by
  obtain ⟨hf,z,w,g,A,B,C,hq,hz,hw,hg,hg₀,hm,hA,hB,hC,hB₀,hC₀,hj⟩ := h
  have hz' : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ z (p a) :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).contMDiff.contMDiffAt.comp _ hq.contMDiffAt
  have hw' : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ w (p a) :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).contMDiff.contMDiffAt.comp _ hq.contMDiffAt
  let J y := LinearMap.det (chartDifferential E E p a y)
  have hJ : ContinuousAt J a := (contMDiffAt_det_of_apply
    (contMDiffAt_chartDifferential (hp a))).continuousAt
  have hn : J a ≠ 0 := det_chartDifferential_ne_zero hd
  have ha := (hp a).continuousAt
  refine ⟨hf.comp _ (hp a),z ∘ p,w ∘ p,g,
    (fun y ↦ J y * A (p y)),(fun y ↦ J y * B (p y)),(fun y ↦ J y * C (p y)),
    hd.comp 𝓘(ℂ,ℂ × ℂ) (ℂ × ℂ) hq,hz,hw,hg,hg₀,hm,hJ.mul (hA.comp ha),hJ.mul (hB.comp ha),hJ.mul (hC.comp ha),
    mul_ne_zero hn hB₀,mul_ne_zero hn hC₀,?_⟩
  filter_upwards [ha.eventually hj,ha.eventually (eventually_contMDiffAt_scalar hf),
    ha.eventually (eventually_contMDiffAt_scalar hz'),ha.eventually (eventually_contMDiffAt_scalar hw'),
    (chartAt E a).open_source.mem_nhds (mem_chart_source E a),
    ha.eventually ((chartAt E (p a)).open_source.mem_nhds (mem_chart_source E (p a)))]
    with y hy hf' hz' hw' h₁ h₂
  rw [chartWedge_comp k h₁ h₂ (hp y) hf' hw',chartWedge_comp k h₁ h₂ (hp y) hf' hz',
    hy.1,hy.2,mul_add]
  simp only [J,comp_apply,mul_assoc,and_self]

end ComplexGeometry
