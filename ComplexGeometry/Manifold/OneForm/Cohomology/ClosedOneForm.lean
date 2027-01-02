module

public import ComplexGeometry.Manifold.OneForm.Integral.OneFormPullback
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# The closedness condition on one-forms

In real coordinates a smooth one-form is closed when the derivative of
its coefficients is symmetric. This is the convention of Mathlib's
Poincaré lemma for one-forms. We also give the vanishing equation for
the exterior derivative on continuous alternating maps.
-/

@[expose] public noncomputable section

open Function Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

namespace RealOneForm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M} {α η : RealOneForm E M}
  {u v : M → ℝ}

/-- Smooth coefficients and the closedness equation on every chart. -/
def Closed (α : RealOneForm E M) : Prop :=
  ∀ i : M, let e := chartAt E i
    ContDiffOn ℝ ∞ (α.coeff e.symm) e.target ∧
      ∀ z ∈ e.target, ∀ v w : E, fderiv ℝ (α.coeff e.symm) z v w =
        fderiv ℝ (α.coeff e.symm) z w v

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {z : F} {f : F → M}

namespace LocallyExact

private theorem smooth_symmetric (h : α.LocallyExact)
    (hf : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f y) :
    ContDiffAt ℝ ∞ (α.coeff f) z ∧
      ∀ v w : F, fderiv ℝ (α.coeff f) z v w = fderiv ℝ (α.coeff f) z w v := by
  obtain ⟨u,hu⟩ := h (f z)
  have hc := hu.coeff_eventuallyEq hf
  have hs : ContDiffAt ℝ ∞ (u ∘ f) z :=
    contMDiffAt_iff_contDiffAt.mp (hu.smooth.comp z hf.self_of_nhds)
  refine ⟨(hs.fderiv_right (m := ∞) (by simp)).congr_of_eventuallyEq hc,?_⟩
  rw [hc.fderiv_eq]
  exact hs.isSymmSndFDerivAt (by simp)

theorem closed [IsManifold 𝓘(ℝ,E) ∞ M] (h : α.LocallyExact) : α.Closed := by
  intro i
  let e := chartAt E i
  have he {z : E} (hz : z ∈ e.target) :
      ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm y :=
    (e.open_target.eventually_mem hz).mono fun _ hy ↦
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas i) hy
  exact ⟨fun _ hz ↦ (h.smooth_symmetric (he hz)).1.contDiffWithinAt,
    fun _ hz ↦ (h.smooth_symmetric (he hz)).2⟩

theorem extDeriv_eq_zero (h : α.LocallyExact)
    (hf : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f y) :
    extDeriv (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ F ℝ (0 : Fin 1)
      (α.coeff f y)) z = 0 := by
  obtain ⟨u,hu⟩ := h (f z)
  have hs : ContDiffAt ℝ ∞ (u ∘ f) z :=
    contMDiffAt_iff_contDiffAt.mp (hu.smooth.comp z hf.self_of_nhds)
  let g := fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ F (Fin 0) (u (f y))
  have hg : ContDiffAt ℝ ∞ g z :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ F ℝ (Fin 0)).contDiff.contDiffAt.comp z hs
  have he : (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ F ℝ (0 : Fin 1)
      (α.coeff f y)) =ᶠ[𝓝 z] extDeriv g := by
    filter_upwards [hu.coeff_eventuallyEq hf] with y hy
    rw [hy]
    exact (extDeriv_constOfIsEmpty (u ∘ f) y).symm
  rw [he.extDeriv_eq]
  exact extDeriv_extDeriv_apply hg (by simp)

end LocallyExact

end RealOneForm

end ComplexGeometry
