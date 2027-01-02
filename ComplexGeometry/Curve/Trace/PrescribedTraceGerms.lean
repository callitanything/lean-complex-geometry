module

import ComplexGeometry.Fibration.Section.Chart.FiniteFrameGerms
public import ComplexGeometry.Fibration.Tube.Section.TubeGerm
import ComplexGeometry.Curve.Map.FiberRootCover
public import ComplexGeometry.Curve.Map.FiberPowerCharts
import ComplexGeometry.Curve.Germ.CurveAtlasOrder

/-!
# Realizing independent analytic germs in the power charts
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti.RiemannSurface

variable {D B : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {q : D → B} {b : B}

namespace LineCocycle

variable [T2Space D] (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q)
  (hc : IsClosedMap q) (hf : ∀ t, (q ⁻¹' {t}).Finite)
  {ι : Type*} {L : LineCocycle ℂ D ι}

include hc hf in
omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem exists_openCoeff_powerChart (A : FiberPowerCharts q b) (L : LineCocycle ℂ D ι)
    (g : ↥(q ⁻¹' {b}) → ℂ → ℂ) (hg : ∀ i, AnalyticAt ℂ (g i) 0) :
    ∃ (U : Opens B) (_ : b ∈ U) (v : L.sectionsOn (fiberTube hq.continuous U)),
      ∀ i : ↥(q ⁻¹' {b}), (L.openCoeff v (L.indexAt i.val) ∘ (A.chart i).symm)
        =ᶠ[𝓝 (0 : ℂ)] g i := by
  have hh (i : ↥(q ⁻¹' {b})) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (g i ∘ A.chart i) i.val := by
    apply contMDiffAt_comp_curveChart (A.compatible i) (A.mem i)
    rw [A.center i]
    exact hg i
  obtain ⟨U,hb,f,hf',he⟩ := L.exists_sectionsOn_of_finite_germs hq.continuous hc
    (hf b) (fun i ↦ g i ∘ A.chart i) hh
  let v : L.sectionsOn (fiberTube hq.continuous U) := ⟨_,hf'⟩
  refine ⟨U,hb,v,fun i ↦ ?_⟩
  have ht := ((A.chart i).continuousAt_symm ((A.chart i).map_source (A.mem i))).tendsto
  rw [(A.chart i).left_inv (A.mem i), A.center i] at ht
  have hi : i.val ∈ fiberTube hq.continuous U :=
    show q i.val ∈ U from (show q i.val = b from i.property).symm ▸ hb
  filter_upwards [ht.eventually ((fiberTube hq.continuous U).isOpen.mem_nhds hi),
    ht.eventually (he i), (A.chart i).open_target.mem_nhds (A.center_target i)] with z hz hv hz'
  rw [Function.comp_apply, L.openCoeff_apply v _ (⟨_,hz⟩ : fiberTube hq.continuous U)]
  rw [Function.comp_apply, (A.chart i).right_inv hz'] at hv
  exact hv

end LineCocycle

end ComplexGeometry
