module

import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.Differential
import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.Cutoff
public import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.Global
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic
import ANNS.ChapterIII.DolbeaultGrothendieckSmooth
import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.Action

/-!
# Local solutions of the equation for `∂̄`

If `∂̄β` vanishes near a point, for a smooth form `β` of type `(p, q + 1)`, then `β = ∂̄u` near the
point for a smooth form `u` of type `(p, q)` on the manifold.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.FormComparison
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame.Connection
open ANNS.ChapterIII.Bidegree.Frame (realize realize_pull)
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open ANNSComparison ANNSComparison.FormSheaf TopologicalSpace Filter
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) {p q : ℕ}

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

omit [T2Space M] in
/-- A smooth function on the manifold is smooth in every display. -/
theorem smoothOn_function (f : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ 0) :
    (trivialData E M e).SmoothOn ⊤ (fun y ↦ f.val y 0) := by
  intro a z hz
  let a' : (trivialData E M e).Display := (trivialData E M e).display a.val.chart a.val.admitted
    ((trivialData E M e).localFrame ())
  let r : (trivialData E M e).Form ⊤ 0 0 := (formEquiv e 0 0).symm
    ⟨f, TauCeti.SmoothForm.isOfType_zero_zero f J₀⟩
  have hr (y : M) : value e r y = f.val y := congrFun (congrArg (fun φ : typedForms E M 0 0 ↦
    φ.val.val) ((formEquiv e 0 0).apply_symm_apply
      ⟨f, TauCeti.SmoothForm.isOfType_zero_zero f J₀⟩)) y
  let l : Alg a.val.chart.dim →ₗ[ℂ] ℂ :=
    { toFun := fun w ↦ realize (n := a.val.chart.dim) 0 w 0
      map_add' := fun u v ↦ by rw [map_add]; rfl
      map_smul' := fun c u ↦ by rw [map_smul]; rfl }
  have hv {y : ComplexTangent.H a.val.chart.dim} (hy : y ∈ a.val.chart.e.target) :
      f.val (a.val.chart.e.symm y) 0 =
        l (evaluate (n := a.val.chart.dim) a'.domain y (r.val ⟨a', le_top⟩ 0)) := by
    let x := a.val.chart.e.symm y
    have hb : x ∈ a'.base := ⟨a.val.chart.e.map_target hy, Set.mem_univ _⟩
    have h := Form.point_change r a' (pointDisplay e x) hb
      (mem_pointDisplay e (mem_chart_source E x)) trivial 0
    have hc : a'.coefficient (pointDisplay e x) 0 0 x = 1 := coefficient_pointDisplay e x x x
    have hr' : a'.e x = y := a.val.chart.e.right_inv hy
    rw [Fin.sum_univ_one, hc, one_smul, hr'] at h
    have h₁ : Form.point r a' x 0 =
        evaluate (n := a.val.chart.dim) a'.domain y (r.val ⟨a', le_top⟩ 0) :=
      (Form.point_eq r a' le_top hb 0).trans (congrArg (fun z ↦
        evaluate (n := a.val.chart.dim) a'.domain z (r.val ⟨a', le_top⟩ 0)) hr')
    rw [← h₁, h, ← hr x]
    have h₀ := realize_pull (d := 0) (fderiv ℂ (a'.coords (pointDisplay e x)) y) 0
      (Form.point r (pointDisplay e x) x 0)
    refine Eq.trans ?_ h₀
    refine congrArg (realize (n := n) 0 (Form.point r (pointDisplay e x) x 0)) ?_
    exact Subsingleton.elim _ _
  have hD {y : ComplexTangent.H a.val.chart.dim} (hy : y ∈ a.val.chart.e.target) :
      y ∈ a'.domain := by
    have h := a'.to_domain
      (show a.val.chart.e.symm y ∈ a'.base from ⟨a.val.chart.e.map_target hy, Set.mem_univ _⟩)
    exact (a.val.chart.e.right_inv hy) ▸ h
  have ht : z ∈ a.val.chart.e.target := hz.1
  refine ContDiffAt.contDiffWithinAt ?_
  refine ((ANNS.ChapterIII.Bidegree.WithFrame.smooth_coordinate (r.val ⟨a', le_top⟩ 0) l).contDiffAt
    (a'.domain.isOpen.mem_nhds (hD ht))).congr_of_eventuallyEq ?_
  filter_upwards [a.val.chart.e.open_target.eventually_mem ht] with y hy
  exact hv hy

/-- There is a smooth function which is one near a point and vanishes near the complement of a given
neighborhood. -/
theorem exists_cutoff_function {W : Opens M} {x : M} (hx : x ∈ W) :
    ∃ f : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ 0, (∀ᶠ y in 𝓝 x, f.val y 0 = 1) ∧
      ∀ y ∉ W, ∀ᶠ z in 𝓝 y, f.val z 0 = 0 := by
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x).mem_iff.mp
    (W.isOpen.mem_nhds hx)
  have hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y ↦ ((χ y : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp χ.contMDiff
  let F : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, ℂ) M ℂ ∞ := ⟨_, hs⟩
  have : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by simp)
  have hF (y : M) : (TauCeti.SmoothForm.ofFunction F).val y 0 = ((χ y : ℝ) : ℂ) := by
    rw [TauCeti.SmoothForm.coe_ofFunction]
    simp [F]
  refine ⟨TauCeti.SmoothForm.ofFunction F, ?_, fun y hy ↦ ?_⟩
  · filter_upwards [χ.eventuallyEq_one] with y hy
    rw [hF, hy]
    simp
  · have h₀ := notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hy (hχ h))
    filter_upwards [h₀] with z hz
    rw [hF, hz]
    simp

/-- A form on an open neighborhood of a point agrees near the point with a form on the manifold. -/
theorem exists_form_extension_near {W : Opens M} {x : M} (hx : x ∈ W)
    (v : (trivialData E M e).Form W p q) :
    ∃ (w : (trivialData E M e).Form ⊤ p q) (T : Opens M) (hT : T ≤ W), x ∈ T ∧
      (trivialData E M e).restrictForm p q le_top w =
        (trivialData E M e).restrictForm p q hT v := by
  obtain ⟨f, h₁, h₀⟩ := exists_cutoff_function (E := E) hx
  have hf : (trivialData E M e).SmoothOn W (fun y ↦ f.val y 0) := fun a ↦
    smoothOn_function e f ⟨a.val, le_top⟩
  have hv : VanishesOutside ⊤ (hf.mul v) :=
    vanishesOutside_mul hf v fun y _ hy ↦ h₀ y hy
  obtain ⟨T₀, hT₀, ho, hxT⟩ := mem_nhds_iff.mp h₁
  let T : Opens M := ⟨T₀ ∩ W, ho.inter W.isOpen⟩
  have hT : T ≤ W := fun y hy ↦ hy.2
  refine ⟨extendZero (hf.mul v) hv, T, hT, ⟨hxT, hx⟩, ?_⟩
  rw [restrict_extendZero _ hv T le_top hT]
  refine Form.point_ext fun a y ha hy i ↦ ?_
  rw [Form.point_restrict _ a hT ha hy, Form.point_restrict _ a hT ha hy,
    point_mul hf v a ha (hT hy), show f.val y 0 = 1 from hT₀ hy.1, one_smul]

/-- **Local solution of `∂̄u = β`.** If `∂̄β` vanishes near a point, for a form `β` of type
`(p, q + 1)`, then there is a form `u` of type `(p, q)` on the manifold with `∂̄u = β` near the
point. -/
theorem exists_delBar_eq_near (β : typedForms E M p (q + 1)) {x : M}
    (h : ∀ᶠ y in 𝓝 x, ((J₀).delBar β.val).val y = 0) :
    ∃ u : typedForms E M p q, ∀ᶠ y in 𝓝 x, ((J₀).delBar u.val).val y = β.val.val y := by
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let b : (trivialData E M e).Form ⊤ p (q + 1) := (formEquiv e p (q + 1)).symm β
  have hb : formEquiv e p (q + 1) b = β := (formEquiv e p (q + 1)).apply_symm_apply β
  have hbv (y : M) : value e b y = β.val.val y :=
    congrFun (congrArg (fun φ : typedForms E M p (q + 1) ↦ φ.val.val) hb) y
  obtain ⟨W₀, hW₀, ho, hxW⟩ := mem_nhds_iff.mp h
  let W : Opens M := ⟨W₀, ho⟩
  let bW := (trivialData E M e).restrictForm p (q + 1) (le_top : W ≤ ⊤) b
  have hz : (trivialData E M e).dbar W p (q + 1) bW = 0 := by
    refine value_injective e fun y hy ↦ ?_
    have h₁ : value e ((trivialData E M e).dbar W p (q + 1) bW) y =
        value e ((trivialData E M e).dbar ⊤ p (q + 1) b) y :=
      value_restrictForm e le_top ((trivialData E M e).dbar ⊤ p (q + 1) b) hy
    have h₂ : value e ((trivialData E M e).dbar ⊤ p (q + 1) b) y = ((J₀).delBar β.val).val y := by
      rw [← hb, ← formEquiv_dbar]
      rfl
    have h₃ : value e (0 : (trivialData E M e).Form W p (q + 1 + 1)) y = 0 := by
      rw [← zero_smul ℂ (0 : (trivialData E M e).Form W p (q + 1 + 1)), value_smul]
      exact zero_smul ℂ (value e (0 : (trivialData E M e).Form W p (q + 1 + 1)) y)
    rw [h₁, h₂, h₃]
    exact hW₀ hy
  obtain ⟨T, hxT, hT, hs⟩ := lemma_2_114_smooth (trivialData E M e) (U := W) hxW
  obtain ⟨v, hv⟩ := hs bW hz
  obtain ⟨w, R, hR, hxR, hw⟩ := exists_form_extension_near e hxT v
  refine ⟨formEquiv e p q w, ?_⟩
  filter_upwards [R.isOpen.mem_nhds hxR] with y hy
  have h₁ : ((J₀).delBar (formEquiv e p q w).val).val y =
      value e ((trivialData E M e).dbar ⊤ p q w) y := by
    rw [← formEquiv_dbar]
    rfl
  have h₂ : value e ((trivialData E M e).dbar R p q
      ((trivialData E M e).restrictForm p q le_top w)) y =
        value e ((trivialData E M e).dbar ⊤ p q w) y :=
    value_restrictForm e le_top ((trivialData E M e).dbar ⊤ p q w) hy
  have h₃ : value e ((trivialData E M e).dbar R p q
      ((trivialData E M e).restrictForm p q hR v)) y =
        value e ((trivialData E M e).dbar T p q v) y :=
    value_restrictForm e hR ((trivialData E M e).dbar T p q v) hy
  rw [h₁, ← h₂, hw, h₃, hv, value_restrictForm e hT bW (hR hy),
    value_restrictForm e le_top b (hT (hR hy)), hbv]

end ComplexGeometry.FormComparison
