module

public import ComplexGeometry.Manifold.Flow.Local.FiberFlowAt
import ComplexGeometry.Manifold.Embedding.SliceCoordinates
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Local translation in a time coordinate
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold Metric
open scoped ContDiff Manifold Topology NNReal

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {B : Type*} {p : X → B} {V : X → E} {F G : ℂ → X → X} {x : X} {t : ℂ}
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace B] [ChartedSpace D B]

theorem HasFiberTimeCoordinate.exists_local_flow
    (hp : Continuous p) (h : HasFiberTimeCoordinate D p V x) :
    ∃ F : ℂ → X → X, ∀ᶠ z in 𝓝 ((0 : ℂ),x), IsFiberFlowAt p V F z.1 z.2 := by
  obtain ⟨φ,hφ,hpφ,hv⟩ := h
  let Q (z : ℂ × X) := φ z.2 + (z.1,0)
  let F (s : ℂ) (y : X) := hφ.localInverse (Q (s,y))
  have hq {z : ℂ × X} (hz : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × D) ∞ φ z.2) :
      ContMDiffAt ((𝓘(ℂ)).prod 𝓘(ℂ,E)) 𝓘(ℂ,ℂ × D) ∞ Q z :=
    (hz.contMDiffAt.comp z contMDiff_snd.contMDiffAt).add
      (contMDiff_fst.contMDiffAt.prodMk_space contMDiffAt_const)
  have h0 : Q (0,x) = φ x := by simp [Q]
  have hqt : Tendsto Q (𝓝 (0,x)) (𝓝 (φ x)) := by
    rw [← h0]
    exact (hq hφ).continuousAt
  have hFt : Tendsto (uncurry F) (𝓝 (0,x)) (𝓝 x) := by
    have hh := hφ.localInverse_isLocalDiffeomorphAt.contMDiffAt.continuousAt.tendsto
    rw [hφ.localInverse_left_inv hφ.localInverse_mem_target] at hh
    exact hh.comp hqt
  have hs := hp.continuousAt.preimage_mem_nhds
    ((chartAt D (p x)).open_source.mem_nhds (mem_chart_source D (p x)))
  have ht : Tendsto Prod.snd (𝓝 ((0 : ℂ),x)) (𝓝 x) := continuousAt_snd
  refine ⟨F,?_⟩
  filter_upwards [ht.eventually (eventually_isLocalDiffeomorphAt hφ),
    ht.eventually (hφ.localInverse.open_target.eventually_mem hφ.localInverse_mem_target),
    ht.eventually hs,hFt.eventually hs,hFt.eventually hv,
    hFt.eventually (eventually_isLocalDiffeomorphAt hφ),
    hqt.eventually (hφ.localInverse.open_source.eventually_mem hφ.localInverse_mem_source)]
      with z hz hzt hy hpF hvF hφF hQs
  have hF : ContMDiffAt ((𝓘(ℂ)).prod 𝓘(ℂ,E)) 𝓘(ℂ,E) ∞ (uncurry F) z :=
    (hφ.localInverse.isLocalDiffeomorphAt _ _ _ hQs).contMDiffAt.comp z (hq hz)
  refine ⟨?_,?_,hF,?_⟩
  · simp only [F,Q,Prod.mk_zero_zero,add_zero,hφ.localInverse_left_inv hzt]
  · apply (chartAt D (p x)).injOn hpF hy
    rw [← hpφ,← hpφ]
    exact (congrArg Prod.snd (hφ.localInverse_right_inv hQs)).trans (add_zero _)
  · have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ (fun s ↦ F s z.2) z.1 :=
      hF.comp (f := fun s ↦ (s,z.2)) z.1 (contMDiffAt_id.prodMk contMDiffAt_const)
    apply (isTrajectoryAt_iff_coordinate_deriv hφF hc).mpr
    change modelDifferential E (ℂ × D) φ (F z.1 z.2) (V (F z.1 z.2)) = (1,0) at hvF
    rw [hvF]
    have he : (φ ∘ fun s ↦ F s z.2) =ᶠ[𝓝 z.1] fun s ↦ φ z.2 + (s,0) := by
      have hc' : ContinuousAt (fun s ↦ Q (s,z.2)) z.1 :=
        (hq hz).continuousAt.tendsto.comp
          (show Tendsto (fun s ↦ (s,z.2)) (𝓝 z.1) (𝓝 z) from
            continuousAt_id.prodMk_nhds continuousAt_const)
      filter_upwards [hc'.preimage_mem_nhds (hφ.localInverse.open_source.mem_nhds hQs)]
        with s hs
      exact hφ.localInverse_right_inv hs
    exact (((hasFDerivAt_prodMk_left z.1 (0 : D) (𝕜 := ℂ)).hasDerivAt).const_add
      (φ z.2)).congr_of_eventuallyEq he

end ComplexGeometry
