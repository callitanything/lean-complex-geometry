module

import ComplexGeometry.Analysis.Lattice.Sum.AnalyticLatticeSum
public import ComplexGeometry.Analysis.Lattice.Sum.InversePowers
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Holomorphic lattice sums on a complex curve
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]

theorem contMDiffAt_latticeSum {L : B → Submodule ℤ ℂ} {u v : B → ℂ} {b : B} {k : ℕ}
    (hk : 2 < k) (h : ∀ᶠ c in 𝓝 b, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ u c ∧
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ v c ∧ LinearIndependent ℝ ![u c,v c] ∧
      L c = Submodule.span ℤ {u c,v c}) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun c ↦ latticeSum (L c) k) b := by
  let e := chartAt ℂ b
  have hb : b ∈ e.source := mem_chart_source ℂ b
  have hs : Tendsto e.symm (𝓝 (e b)) (𝓝 b) := by
    simpa only [e.left_inv hb] using (e.continuousAt_symm (e.map_source hb)).tendsto
  have ht : AnalyticAt ℂ (fun z ↦ latticeSum ((L ∘ e.symm) z) k) (e b) := by
    apply analyticAt_latticeSum (u := u ∘ e.symm) (v := v ∘ e.symm) hk
    filter_upwards [hs.eventually h,e.open_target.mem_nhds (e.map_source hb)] with z hz he
    have hh : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ e.symm z :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas b) he
    exact ⟨(hz.1.comp z hh).contDiffAt.differentiableAt (by simp),
      (hz.2.1.comp z hh).contDiffAt.differentiableAt (by simp),hz.2.2⟩
  have he : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ e b :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas b) hb
  apply (ht.contDiffAt.contMDiffAt.comp b he).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hb] with c hc
  simp only [comp_apply,e.left_inv hc]

end ComplexGeometry
