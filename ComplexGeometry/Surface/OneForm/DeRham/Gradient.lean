module

public import ComplexGeometry.Surface.OneForm.DeRham.ChartChange
public import ComplexGeometry.Manifold.OneForm.Holomorphic.LocallyConstant
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# The differential of a function in any chart
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicDeRham

open Module Metric

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {x a b : X} {α β : X → E →L[ℂ] ℂ}
  (e : Basis (Fin 2) ℂ E)

theorem gradient_comp_chart {g : E → ℂ} (ha : x ∈ (chartAt E a).source)
    (hg : ContDiffAt ℂ ∞ g (chartAt E a x)) :
    chartCovector (mvfderiv 𝓘(ℂ,E) (g ∘ chartAt E a)) a x =
      fderiv ℂ g (chartAt E a x) := by
  have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E a) x :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas a) ha
  have he := mvfderiv_comp x (hg.contMDiffAt.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp))
  rw [mvfderiv_eq_fderiv, mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℂ,E)) ha] at he
  ext v
  rw [chartCovector, he]
  change fderiv ℂ g _ (tangentCoordChange 𝓘(ℂ,E) x a x
    (tangentCoordChange 𝓘(ℂ,E) a x x v)) = _
  rw [tangentCoordChange_comp (by
    simp only [extChartAt_source]
    exact ⟨⟨ha,mem_chart_source E x⟩,ha⟩)]
  rw [tangentCoordChange_self (by simpa using ha)]

theorem inChart_gradient {f : X → ℂ} (ha : x ∈ (chartAt E a).source)
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f y) :
    inChart (mvfderiv 𝓘(ℂ,E) f) a =ᶠ[𝓝 (chartAt E a x)]
      fderiv ℂ (f ∘ (chartAt E a).symm) := by
  let c := chartAt E a
  have he : (f ∘ c.symm) ∘ c =ᶠ[𝓝 x] f :=
    (c.open_source.eventually_mem ha).mono fun y hy ↦ congrArg f (c.left_inv hy)
  have ht := c.tendsto_symm ha
  filter_upwards [c.open_target.eventually_mem (c.map_source ha),ht.eventually hf,
    ht.eventually he.eventuallyEq_nhds] with z hz hfz hez
  have hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ c.symm z :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas a) hz
  have hh : ContDiffAt ℂ ∞ (f ∘ c.symm) (c (c.symm z)) := by
    rw [c.right_inv hz]
    exact (hfz.comp z hg).contDiffAt
  have hd := gradient_comp_chart (c.map_target hz) hh
  rw [c.right_inv hz] at hd
  change chartCovector (mvfderiv 𝓘(ℂ,E) f) a (c.symm z) = _
  rw [chartCovector] at hd ⊢
  rw [show mvfderiv 𝓘(ℂ,E) ((f ∘ c.symm) ∘ c) (c.symm z) =
    mvfderiv 𝓘(ℂ,E) f (c.symm z) from hez.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ))] at hd
  exact hd

theorem differential_gradient {f : X → ℂ}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f y) :
    differential e (mvfderiv 𝓘(ℂ,E) f) x = 0 := by
  have hx := mem_chart_source E x
  have hs : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E x).symm (chartAt E x x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x)
      ((chartAt E x).map_source hx)
  exact (exterior_congr e (inChart_gradient hx hf)).trans (exterior_fderiv e
    (hf.self_of_nhds.comp_of_eq hs ((chartAt E x).left_inv hx)).contDiffAt)

end ComplexGeometry.HolomorphicDeRham
