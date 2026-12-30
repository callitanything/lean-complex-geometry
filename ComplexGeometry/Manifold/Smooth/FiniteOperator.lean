module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Smooth finite-dimensional families of complex linear maps -/

@[expose] public noncomputable section

open scoped ContDiff Manifold

namespace ComplexGeometry

variable {E H X F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {U : Set X} {T : X → F →L[ℂ] G}

/-- A family of complex-linear maps is real smooth exactly when all its
point evaluations are real smooth. -/
theorem contMDiffOn_complexCLM_iff :
    ContMDiffOn I 𝓘(ℝ,F →L[ℂ] G) ∞ T U ↔
      ∀ w : F, ContMDiffOn I 𝓘(ℝ,G) ∞ (fun x ↦ T x w) U := by
  constructor
  · intro h w
    exact ((ContinuousLinearMap.apply ℂ G w).restrictScalars ℝ).contMDiff.comp_contMDiffOn h
  · intro h
    let b := Module.finBasis ℂ F
    have hr (x : X) : T x = ∑ i, (b.coord i).toContinuousLinearMap.smulRight (T x (b i)) := by
      ext w
      simp
      simp_rw [← map_smul, ← map_sum, b.sum_repr]
    have hs : ContMDiffOn I 𝓘(ℝ,F →L[ℂ] G) ∞
        (fun x ↦ ∑ i, (b.coord i).toContinuousLinearMap.smulRight (T x (b i))) U := by
      apply contMDiffOn_finsetSum
      intro i hi
      exact (((StrongDual.smulRightL ℂ F G) (b.coord i).toContinuousLinearMap).restrictScalars ℝ).contMDiff.comp_contMDiffOn (h (b i))
    exact hs.congr (fun x _ ↦ hr x)

omit [FiniteDimensional ℂ F] in
/-- A smooth family may be evaluated on a smoothly varying vector. -/
theorem ContMDiffOn.complexCLM_apply
    (hT : ContMDiffOn I 𝓘(ℝ,F →L[ℂ] G) ∞ T U) {v : X → F}
    (hv : ContMDiffOn I 𝓘(ℝ,F) ∞ v U) :
    ContMDiffOn I 𝓘(ℝ,G) ∞ (fun x ↦ T x (v x)) U := by
  have hr : ContMDiffOn I 𝓘(ℝ,F →L[ℝ] G) ∞ (fun x ↦ (T x).restrictScalars ℝ) U :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ F G ℝ ℝ).toContinuousLinearMap.contMDiff.comp_contMDiffOn hT
  exact hr.clm_apply hv

variable {F' G' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F']
  [NormedAddCommGroup G'] [NormedSpace ℂ G']

omit [FiniteDimensional ℂ F] in
/-- Fixed complex-linear maps can be composed on either side. -/
theorem ContMDiffOn.complexCLM_comp_fixed
    (hT : ContMDiffOn I 𝓘(ℝ,F →L[ℂ] G) ∞ T U)
    (pre : F' →L[ℂ] F) (post : G →L[ℂ] G') :
    ContMDiffOn I 𝓘(ℝ,F' →L[ℂ] G') ∞ (fun x ↦ (post.comp (T x)).comp pre) U := by
  let L : (F →L[ℂ] G) →L[ℂ] (F' →L[ℂ] G') :=
    ((ContinuousLinearMap.compL ℂ F' F G').flip pre).comp
      (ContinuousLinearMap.compL ℂ F G G' post)
  exact (L.restrictScalars ℝ).contMDiff.comp_contMDiffOn hT

end ComplexGeometry
