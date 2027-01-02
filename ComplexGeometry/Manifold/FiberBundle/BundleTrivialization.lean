module

public import ComplexGeometry.Manifold.FiberBundle.BundleChart
import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube

/-!
# A holomorphic bundle chart as a biholomorphism over the chosen open set
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped ContDiff Manifold

namespace ComplexGeometry.HolomorphicBundleChart

variable {E D W F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace F] [ChartedSpace W F]
  {X B : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace D B] {f : X → B} {U : Opens B}
  (t : HolomorphicBundleChart E D W F f (U : Set B))
  (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ f)

/-- The base is the second factor, as for a family over a parameter domain. -/
def fiberTubeEquiv :
    (F × U) ≃ₘ^∞⟮𝓘(ℂ, W).prod 𝓘(ℂ, D), 𝓘(ℂ, E)⟯ fiberTube hf.continuous U where
  toFun q := ⟨t.coord q.2.val q.1, show f (t.coord q.2.val q.1) ∈ U by
    rw [t.coord_proj q.2.property]; exact q.2.property⟩
  invFun y := ((t.chart y.val).2, tubeProjection hf.continuous U y)
  left_inv q := by
    have he := t.chart.right_inv (t.mem_target q.2.property q.1)
    exact Prod.ext (congrArg Prod.snd he) (Subtype.ext (t.coord_proj q.2.property q.1))
  right_inv y := by
    have hy := t.mem_source (y := y.val) y.property
    apply Subtype.ext
    change t.chart.symm (f y.val, (t.chart y.val).2) = y.val
    rw [← t.fst y.val hy, Prod.mk.eta]
    exact t.chart.left_inv hy
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff (fiberTube hf.continuous U) _).mp
    have h : ContMDiff (𝓘(ℂ, W).prod 𝓘(ℂ, D)) (𝓘(ℂ, D).prod 𝓘(ℂ, W)) ∞
        (fun q : F × U ↦ (q.2.val,q.1)) :=
      (contMDiff_subtypeVal.comp contMDiff_snd).prodMk contMDiff_fst
    exact t.chart.contMDiffOn_invFun.comp_contMDiff h (fun q ↦ t.mem_target q.2.property q.1)
  contMDiff_invFun := by
    have hv : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
        (Subtype.val : fiberTube hf.continuous U → X) := contMDiff_subtypeVal
    have h := t.chart.contMDiffOn_toFun.comp_contMDiff hv
      (fun y ↦ t.mem_source (y := y.val) y.property)
    exact (contMDiff_snd.comp h).prodMk (contMDiff_tubeProjection hf U)

theorem tubeProjection_fiberTubeEquiv (q : F × U) :
    tubeProjection hf.continuous U (t.fiberTubeEquiv hf q) = q.2 :=
  Subtype.ext (t.coord_proj q.2.property q.1)

end ComplexGeometry.HolomorphicBundleChart
