module

import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormPoincare
public import ComplexGeometry.Manifold.OneForm.Cohomology.ClosedOneForm
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Comparison with the exterior derivative in coordinates
-/

@[expose] public noncomputable section

open Function Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

namespace RealOneForm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M} {α η : RealOneForm E M}
  {u v : M → ℝ}

theorem extDeriv_eval {g : E → E →L[ℝ] ℝ} {z : E} (hg : DifferentiableAt ℝ g z) (v w : E) :
    extDeriv (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
      (g y)) z ![v,w] = fderiv ℝ g z v w - fderiv ℝ g z w v := by
  have hd : DifferentiableAt ℝ (fun y ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (g y)) z :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (0 : Fin 1)).differentiableAt.comp z hg
  have he (a b : E) : fderiv ℝ (fun y ↦ g y a) z b = fderiv ℝ g z b a := by
    rw [fderiv_clm_apply hg (differentiableAt_const a)]
    simp
  rw [extDeriv_apply hd,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_smul,← sub_eq_add_neg]
  exact congrArg₂ (· - ·) (he w v) (he v w)

theorem closed_iff_extDeriv [IsManifold 𝓘(ℝ,E) ∞ M] :
    α.Closed ↔ ∀ i : M, let e := chartAt E i
      ContDiffOn ℝ ∞ (α.coeff e.symm) e.target ∧
        ∀ z ∈ e.target, extDeriv (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ
          (0 : Fin 1) (α.coeff e.symm y)) z = 0 := by
  constructor
  · intro h i
    let e := chartAt E i
    refine ⟨(h i).1,fun z hz ↦ h.locallyExact.extDeriv_eq_zero ?_⟩
    filter_upwards [e.open_target.eventually_mem hz] with t ht
    exact contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas i) ht
  · intro h i
    let e := chartAt E i
    refine ⟨(h i).1,fun z hz v w ↦ sub_eq_zero.mp ?_⟩
    have hg := ((h i).1.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)
    rw [← extDeriv_eval hg,(h i).2 z hz]
    rfl

end RealOneForm

end ComplexGeometry
