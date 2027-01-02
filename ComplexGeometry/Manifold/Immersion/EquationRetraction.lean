module

public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.AnalyticSet.Equation.RegularEquation

/-!
# Coordinates from a retraction and a local equation of a curve
-/

public section

open Filter Function Module Set IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]

private theorem hasFDerivAt_of_modelDifferential {x : X} {g : X → B}
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x) :
    HasFDerivAt (chartAt ℂ (g x) ∘ g ∘ (chartAt E x).symm)
      (show E →L[ℂ] ℂ from mfderiv 𝓘(ℂ,E) 𝓘(ℂ) g x) (chartAt E x x) := by
  have h := (hg.mdifferentiableAt (by simp)).hasMFDerivAt.2
  rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h
  exact h

omit [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B] in
theorem bijective_pair_of_splitting [FiniteDimensional ℂ E] (hd : finrank ℂ E = 2)
    (i : ℂ →ₗ[ℂ] E) (r t : E →ₗ[ℂ] ℂ)
    (hr : r.comp i = LinearMap.id) (ht : t.comp i = 0) (hs : Surjective t) :
    Bijective (r.prod t) := by
  have hu : Surjective (r.prod t) := by
    rintro ⟨a,b⟩
    obtain ⟨v,hv⟩ := hs b
    refine ⟨i (a - r v) + v, Prod.ext ?_ ?_⟩
    · change r (i (a - r v) + v) = a
      rw [map_add, ← LinearMap.comp_apply, hr, LinearMap.id_apply, sub_add_cancel]
    · change t (i (a - r v) + v) = b
      rw [map_add, ← LinearMap.comp_apply, ht, LinearMap.zero_apply, zero_add, hv]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [hd, finrank_prod])).mpr hu,hu⟩

variable {f : B → X} {b : B} {g : X → B} {t : X → ℂ}
  (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ f b)
  (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g (f b))
  (hr : ∀ᶠ y in 𝓝 b, g (f y) = y)
  (ht : IsRegularEquationAt E (range f) t (f b))

include hf hg hr in
theorem modelDifferential_comp_of_retraction :
    (modelDifferential E ℂ g (f b)).comp (modelDifferential ℂ E f b) = LinearMap.id := by
  have h := mfderiv_comp b (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  have he : g ∘ f =ᶠ[𝓝 b] id := hr
  rw [((hasMFDerivAt_id (I := 𝓘(ℂ)) b).congr_of_eventuallyEq_abuse he).mfderiv] at h
  exact congrArg ContinuousLinearMap.toLinearMap h.symm

include hf ht in
theorem IsRegularEquationAt.modelDifferential_comp :
    (modelDifferential E ℂ t (f b)).comp (modelDifferential ℂ E f b) = 0 := by
  have h := mfderiv_comp b (ht.regular.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  have he : t ∘ f =ᶠ[𝓝 b] fun _ ↦ 0 :=
    (hf.continuousAt.eventually ht.eq_zero).mono fun y hy ↦ hy.mpr (mem_range_self y)
  rw [((hasMFDerivAt_const (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)) (0 : ℂ) b).congr_of_eventuallyEq_abuse he
    ).mfderiv] at h
  exact congrArg ContinuousLinearMap.toLinearMap h.symm

include hf hg hr ht in
theorem hasFDerivAt_retraction_equation [FiniteDimensional ℂ E] (hd : finrank ℂ E = 2) :
    ∃ A : E →L[ℂ] (ℂ × ℂ),
      HasFDerivAt (fun y ↦ (chartAt ℂ b (g ((chartAt E (f b)).symm y)) - chartAt ℂ b b,
        t ((chartAt E (f b)).symm y))) A (chartAt E (f b) (f b)) ∧ Bijective A := by
  have hg' := hasFDerivAt_of_modelDifferential hg
  have hgb : g (f b) = b := hr.self_of_nhds
  have hchart : chartAt ℂ (g (f b)) = chartAt ℂ b := by rw [hgb]
  rw [hchart] at hg'
  refine ⟨_,(hg'.sub_const (chartAt ℂ b b)).prodMk
    (hasFDerivAt_of_modelDifferential ht.regular),?_⟩
  exact bijective_pair_of_splitting hd _ _ _ (modelDifferential_comp_of_retraction hf hg hr)
    (ht.modelDifferential_comp hf) (ht.surjective (ht.zero_iff.mpr (mem_range_self b)))

end ComplexGeometry
