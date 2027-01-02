module

import ComplexGeometry.Manifold.Function.SquareMaximum
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# The corrected square on a connected open neighborhood
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

/-- No connectedness assumption is imposed on the full domain. -/
theorem eventually_eq_of_square_im_max {g f : X → ℂ}
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ g) (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f)
    (x : X) (hm : ∀ y, ‖g y‖ ^ 2 / 2 - (f y).im ≤ ‖g x‖ ^ 2 / 2 - (f x).im) :
    ∀ᶠ y in 𝓝 x, g y = g x ∧ f y = f x := by
  let := ChartedSpace.locallyConnectedSpace E X
  obtain ⟨V,_,ho,hx,hc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance x univ univ_mem
  let U : Opens X := ⟨V,ho⟩
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hc.isPreconnected
  have hgu : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y : U ↦ g y) :=
    hg.comp (contMDiff_subtypeVal (U := U))
  have hfu : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y : U ↦ f y) :=
    hf.comp (contMDiff_subtypeVal (U := U))
  filter_upwards [ho.mem_nhds hx] with y hy
  exact eq_of_square_im_max (hgu.mdifferentiable (by simp)) (hfu.mdifferentiable (by simp))
    ⟨x,hx⟩ (fun y ↦ hm y) ⟨y,hy⟩

end ComplexGeometry
