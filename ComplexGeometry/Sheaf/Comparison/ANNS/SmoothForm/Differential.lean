module

import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.TypeDecomposition
public import ANNS.ChapterIII.FrameDerivative
public import ANNS.ChapterIII.BundleDolbeault
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic
public import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.Global

/-!
# The operators `∂` and `∂̄` on smooth forms

In a chart the exterior derivative of a form is the sum of the two operators on its coordinates.
Hence `d = ∂ + ∂̄` on a complex manifold, and the operator `∂̄` on forms in coordinate displays is
the operator `∂̄` of the complex structure on smooth forms. The components of `d² = 0` give
`∂² = 0`, `∂̄² = 0` and `∂∂̄ + ∂̄∂ = 0`.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.FormComparison
open ANNS.ChapterIII ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.Frame
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.Bidegree.FiberHodge
open ANNS.ChapterIII.Bidegree.WithFrame ANNS.ChapterIII.ComplexGeometry
open ComplexGeometry.ANNSComparison TopologicalSpace HolBundle.Presentation
open ANNS.ChapterIII.OneOne ExteriorAlgebra
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold TensorProduct

section Local

variable {n d : ℕ} {D : Opens (H n)} {z : H n}

/-- The derivative of a coefficient function in the letters. -/
theorem fderiv_scalar (f : Scalar D) (hz : z ∈ D) (v : H n) : fderiv ℝ f.val z v =
    ∑ i, ((partialOp (direction D) .hol i f).val z * evalOne v (letter .hol (OneOne.e i)) +
      (partialOp (direction D) .anti i f).val z * evalOne v (letter .anti (OneOne.e i))) := by
  rw [Jacobian.expansion (scalar_diff f hz)]
  simp [partial_hol _ _ hz, partial_anti _ _ hz, Frame.hol, Frame.anti, OneOne.e]

private theorem contDiffOn_realize (w : Local D) :
    ContDiffOn ℝ ∞ (fun z ↦ realize d (evaluate D z w)) D := by
  induction w using TensorProduct.inductionOn with
  | tmul f a =>
    simp only [evaluate_basic, map_smul]
    exact f.property.1.smul contDiffOn_const
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb

/-- **The exterior derivative in coordinates.** -/
theorem extDeriv_realize (w : Local D) (hz : z ∈ D) :
    extDeriv (fun z ↦ realize d (evaluate D z w)) z =
      realize (d + 1) (evaluate D z (onForms D .hol w + onForms D .anti w)) := by
  induction w using TensorProduct.inductionOn with
  | tmul f a =>
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    have hf : DifferentiableAt ℝ f.val z := scalar_diff f hz
    rw [extDeriv_apply (((contDiffOn_realize _).contDiffAt (D.isOpen.mem_nhds hz)).differentiableAt
      (by simp))]
    have hr : realize (d + 1) (evaluate D z (onForms D .hol (f ⊗ₜ[ℂ] a) +
        onForms D .anti (f ⊗ₜ[ℂ] a))) v = Frame.evaluate v (evaluate D z
          (onForms D .hol (f ⊗ₜ[ℂ] a) + onForms D .anti (f ⊗ₜ[ℂ] a))) := realize_apply _ _
    rw [hr]
    simp only [evaluate_basic, map_smul, smul_apply, fderiv_smul_const hf,
      ContinuousLinearMap.smulRight_apply]
    simp only [← Int.cast_smul_eq_zsmul ℂ, Int.cast_pow, Int.cast_neg, Int.cast_one, smul_eq_mul,
      realize_apply, fderiv_scalar f hz, onForms, derivative, derive_simple, map_add, map_sum,
      evaluate_basic, map_smul, basisGen, gen, Frame.evaluate_prepend, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold OneOne.e
    ring
  | add a b ha hb =>
    have hd (w : Local D) : DifferentiableAt ℝ (fun z ↦ realize d (evaluate D z w)) z :=
      ((contDiffOn_realize w).contDiffAt (D.isOpen.mem_nhds hz)).differentiableAt (by simp)
    have h : (fun z ↦ realize d (evaluate D z (a + b))) = (fun z ↦ realize d (evaluate D z a)) +
        fun z ↦ realize d (evaluate D z b) := by
      funext z
      simp only [map_add, Pi.add_apply]
    rw [h, extDeriv_add (hd a) (hd b), ha, hb]
    simp only [map_add]
    abel

end Local

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) {p q : ℕ}

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

/-- The coordinates of a form in the chart of a point. -/
def coordinateForm (v : (trivialData E M e).Form ⊤ p q) (x : M) :
    Local (n := n) (pointDisplay e x).domain := v.val ⟨pointDisplay e x, le_top⟩ 0

/-- A smooth form in a chart. -/
theorem inChartAt_toSmoothForm (v : (trivialData E M e).Form ⊤ p q) (x : M) {t : E}
    (ht : t ∈ (chartAt E x).target) : TauCeti.RoughForm.inChartAt (toSmoothForm e v).val x t =
      (realize (n := n) (p + q) (evaluate (n := n) (pointDisplay e x).domain (e t)
        (coordinateForm e v x))).compContinuousLinearMap
          (e.toContinuousLinearMap.restrictScalars ℝ) := by
  refine ContinuousAlternatingMap.ext fun u ↦ ?_
  let y := (chartAt E x).symm t
  have hy : y ∈ (chartAt E x).source := (chartAt E x).map_target ht
  have hyt : chartAt E x y = t := (chartAt E x).right_inv ht
  have h := TauCeti.RoughForm.inChartAt_chart_apply (I := 𝓘(ℝ, E)) (toSmoothForm e v).val x
    (x := y) (by rwa [extChartAt_source]) u
  have hc : extChartAt 𝓘(ℝ, E) x y = t := hyt
  rw [hc] at h
  refine h.trans ((value_eq e v hy trivial fun i ↦ tangentCoordChange 𝓘(ℝ, E) x y y (u i)).trans ?_)
  have hp : Form.point v (pointDisplay e x) y 0 = evaluate (n := n) (pointDisplay e x).domain (e t)
      (coordinateForm e v x) := by
    refine (Form.point_eq v (pointDisplay e x) le_top (mem_pointDisplay e hy) 0).trans ?_
    exact congrArg (fun z : H n ↦ evaluate (n := n) (pointDisplay e x).domain z
      (coordinateForm e v x)) (congrArg e hyt)
  rw [hp]
  exact congrArg _ (funext fun i ↦ congrArg e (tangentCoordChange_cancel hy (u i)))

/-- **The exterior derivative of a form in coordinate displays.** -/
theorem mextDeriv_toSmoothForm (v : (trivialData E M e).Form ⊤ p q) (x : M) :
    TauCeti.mextDeriv (toSmoothForm e v).val x =
      (realize (n := n) (p + q + 1) (evaluate (n := n) (pointDisplay e x).domain (e (chartAt E x x))
        (onForms (pointDisplay e x).domain .hol (coordinateForm e v x) +
          onForms (pointDisplay e x).domain .anti (coordinateForm e v x)))).compContinuousLinearMap
            (e.toContinuousLinearMap.restrictScalars ℝ) := by
  let D : Opens (H n) := (pointDisplay e x).domain
  let w : Local D := coordinateForm e v x
  have hxD : e (chartAt E x x) ∈ D :=
    (pointDisplay e x).to_domain (mem_pointDisplay e (mem_chart_source E x))
  have hev : TauCeti.RoughForm.inChartAt (toSmoothForm e v).val x =ᶠ[𝓝 (chartAt E x x)]
      fun t ↦ (realize (n := n) (p + q) (evaluate D (e t) w)).compContinuousLinearMap
        (e.toContinuousLinearMap.restrictScalars ℝ) := by
    filter_upwards [(chartAt E x).open_target.eventually_mem (mem_chart_target E x)] with t ht
    exact inChartAt_toSmoothForm e v x ht
  have hd : DifferentiableAt ℝ (fun z ↦ realize (n := n) (p + q) (evaluate D z w))
      (e (chartAt E x x)) :=
    ((contDiffOn_realize w).contDiffAt (D.isOpen.mem_nhds hxD)).differentiableAt (by simp)
  have hpull := ContinuousLinearMap.extDerivWithin_pullback
    (e.toContinuousLinearMap.restrictScalars ℝ)
    («ω» := fun z ↦ realize (n := n) (p + q) (evaluate D z w)) (s := Set.univ) (t := Set.univ)
    (x := chartAt E x x) uniqueDiffWithinAt_univ hd.differentiableWithinAt (Set.mapsTo_univ _ _)
  rw [extDerivWithin_univ, extDerivWithin_univ] at hpull
  refine (TauCeti.mextDeriv_eq_extDeriv_inChartAt (I := 𝓘(ℝ, E)) _ x).trans ?_
  refine (hev.extDeriv_eq).trans (hpull.trans ?_)
  exact congrArg (fun φ : Alt n (p + q + 1) ↦ φ.compContinuousLinearMap
    (e.toContinuousLinearMap.restrictScalars ℝ)) (extDeriv_realize w hxD)

variable (p q) in
/-- The form on a tangent space of an element of the exterior algebra. -/
def displayForm (a : Alg n) : E [⋀^Fin (p + q + 1)]→L[ℝ] ℂ :=
  (realize (n := n) (p + q + 1) a).compContinuousLinearMap
    (e.toContinuousLinearMap.restrictScalars ℝ)

omit [FiniteDimensional ℂ E] in
private theorem displayForm_add (a b : Alg n) :
    displayForm e p q (a + b) = displayForm e p q a + displayForm e p q b := by
  simp only [displayForm, map_add]
  rfl

/-- The derivative in the letters of one kind, computed in the preferred chart at `x`, as a form on
the tangent space at `x`. -/
def sidePart (s : Side) (v : (trivialData E M e).Form ⊤ p q) (x : M) :
    E [⋀^Fin (p + q + 1)]→L[ℝ] ℂ :=
  displayForm e p q (evaluate (n := n) (pointDisplay e x).domain (e (chartAt E x x))
    (onForms (pointDisplay e x).domain s (coordinateForm e v x)))

private theorem isOfType_sidePart_hol (v : (trivialData E M e).Form ⊤ p q) (x : M) :
    (sidePart e .hol v x).IsOfType ((J₀).toEndomorphism x) (p + 1) q :=
  isOfType_comp e (by omega)
    (evaluate_type (hol_shift _ (Form.degree v (pointDisplay e x) le_top 0))
    ((pointDisplay e x).to_domain (mem_pointDisplay e (mem_chart_source E x)))) x

private theorem isOfType_sidePart_anti (v : (trivialData E M e).Form ⊤ p q) (x : M) :
    (sidePart e .anti v x).IsOfType ((J₀).toEndomorphism x) p (q + 1) :=
  isOfType_comp e rfl (evaluate_type (anti_shift _ (Form.degree v (pointDisplay e x) le_top 0))
    ((pointDisplay e x).to_domain (mem_pointDisplay e (mem_chart_source E x)))) x

private theorem mextDeriv_split (v : (trivialData E M e).Form ⊤ p q) (x : M) :
    TauCeti.mextDeriv (toSmoothForm e v).val x = sidePart e .hol v x + sidePart e .anti v x := by
  refine (mextDeriv_toSmoothForm e v x).trans ?_
  rw [map_add]
  exact displayForm_add e _ _

/-- The operator `∂` in coordinates. -/
theorem del_toSmoothForm (v : (trivialData E M e).Form ⊤ p q) (x : M) :
    ((J₀).del (toSmoothForm e v)).val x = sidePart e .hol v x := by
  rw [(isOfType_toSmoothForm e v).del_eq, TauCeti.SmoothAlmostComplexStructure.coe_typeProjection,
    TauCeti.mextDerivₗ_apply]
  refine (congrArg _ (mextDeriv_split e v x)).trans ((map_add _ _ _).trans ?_)
  exact (congrArg₂ (· + ·) (isOfType_sidePart_hol e v x).typeProjection_self
    ((isOfType_sidePart_anti e v x).typeProjection_of_ne (by simp))).trans (add_zero _)

/-- The operator `∂̄` in coordinates. -/
theorem delBar_toSmoothForm (v : (trivialData E M e).Form ⊤ p q) (x : M) :
    ((J₀).delBar (toSmoothForm e v)).val x = sidePart e .anti v x := by
  rw [(isOfType_toSmoothForm e v).delBar_eq,
    TauCeti.SmoothAlmostComplexStructure.coe_typeProjection, TauCeti.mextDerivₗ_apply]
  refine (congrArg _ (mextDeriv_split e v x)).trans ((map_add _ _ _).trans ?_)
  exact (congrArg₂ (· + ·) ((isOfType_sidePart_hol e v x).typeProjection_of_ne (by simp))
    (isOfType_sidePart_anti e v x).typeProjection_self).trans (zero_add _)

/-- **The operator `∂̄`** on forms in coordinate displays is that of smooth forms. -/
theorem toSmoothForm_dbar (v : (trivialData E M e).Form ⊤ p q) :
    toSmoothForm e ((trivialData E M e).dbar ⊤ p q v) = (J₀).delBar (toSmoothForm e v) := by
  refine Subtype.ext (funext fun x ↦ Eq.trans ?_ (delBar_toSmoothForm e v x).symm)
  exact congrArg (displayForm e p q) (Form.point_eq ((trivialData E M e).dbar ⊤ p q v)
    (pointDisplay e x) le_top (mem_pointDisplay e (mem_chart_source E x)) 0)

/-- The identification of typed forms commutes with `∂̄`. -/
theorem formEquiv_dbar (v : (trivialData E M e).Form ⊤ p q) :
    (formEquiv e p (q + 1) ((trivialData E M e).dbar ⊤ p q v)).val =
      (J₀).delBar (formEquiv e p q v).val :=
  toSmoothForm_dbar e v

/-- **On a complex manifold, `d = ∂ + ∂̄`.** -/
theorem mextDerivₗ_eq_del_add_delBar {k : ℕ} (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    TauCeti.mextDerivₗ 𝓘(ℝ, E) k φ = (J₀).del φ + (J₀).delBar φ := by
  have hT (p q : ℕ) (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (p + q)) (hφ : φ.IsOfType J₀ p q) :
      TauCeti.mextDerivₗ 𝓘(ℝ, E) (p + q) φ = (J₀).del φ + (J₀).delBar φ := by
    let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
    obtain ⟨v, rfl⟩ := exists_toSmoothForm_eq e hφ
    refine Subtype.ext (funext fun x ↦ ?_)
    refine (congrFun (TauCeti.mextDerivₗ_apply _ _ _) x).trans ((mextDeriv_split e v x).trans ?_)
    exact (congrArg₂ (· + ·) (del_toSmoothForm e v x) (delBar_toSmoothForm e v x)).symm
  rw [← sum_typeProjection φ]
  simp only [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨p, q⟩ hpq ↦ ?_
  obtain rfl := Finset.mem_antidiagonal.mp hpq
  exact hT p q _ (isOfType_typeProjection rfl φ)

theorem isOfType_del {k : ℕ} {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k} (h : φ.IsOfType J₀ p q) :
    ((J₀).del φ).IsOfType J₀ (p + 1) q := by
  rw [h.del_eq]
  exact isOfType_typeProjection (by have := h.add_eq; omega) _

theorem isOfType_delBar {k : ℕ} {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k} (h : φ.IsOfType J₀ p q) :
    ((J₀).delBar φ).IsOfType J₀ p (q + 1) := by
  rw [h.delBar_eq]
  exact isOfType_typeProjection (by have := h.add_eq; omega) _

omit [FiniteDimensional ℂ E] in
/-- Forms of three distinct types with sum zero are zero. -/
private theorem eq_zero_of_add {k : ℕ} {t : Fin 3 → ℕ × ℕ} (ht : Function.Injective t)
    {φ : Fin 3 → TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k}
    (h : ∀ i, (φ i).IsOfType J₀ (t i).1 (t i).2) (h₀ : ∑ i, φ i = 0) (i : Fin 3) : φ i = 0 := by
  have hi := congrArg ((J₀).typeProjection (t i).1 (t i).2) h₀
  rw [map_sum, map_zero, Finset.sum_eq_single i (fun j _ hj ↦
    (h j).typeProjection_of_ne (ht.ne hj.symm)) (by simp), (h i).typeProjection_self] at hi
  exact hi

/-- The three components of `d² = 0` on a form with a type. -/
private theorem squares_of_isOfType {k : ℕ} {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k}
    (h : φ.IsOfType J₀ p q) : (J₀).del ((J₀).del φ) = 0 ∧
      (J₀).del ((J₀).delBar φ) + (J₀).delBar ((J₀).del φ) = 0 ∧
        (J₀).delBar ((J₀).delBar φ) = 0 := by
  have hd : TauCeti.mextDerivₗ 𝓘(ℝ, E) (k + 1) (TauCeti.mextDerivₗ 𝓘(ℝ, E) k φ) = 0 :=
    LinearMap.congr_fun (TauCeti.mextDerivₗ_comp_mextDerivₗ 𝓘(ℝ, E) k) φ
  rw [mextDerivₗ_eq_del_add_delBar φ, map_add, mextDerivₗ_eq_del_add_delBar,
    mextDerivₗ_eq_del_add_delBar] at hd
  let t : Fin 3 → ℕ × ℕ := ![(p + 1 + 1, q), (p + 1, q + 1), (p, q + 1 + 1)]
  have ht : Function.Injective t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢ <;> omega
  have hz := eq_zero_of_add (E := E) (M := M) ht (φ := ![(J₀).del ((J₀).del φ),
      (J₀).del ((J₀).delBar φ) + (J₀).delBar ((J₀).del φ), (J₀).delBar ((J₀).delBar φ)])
    (fun i ↦ by
      fin_cases i
      · exact isOfType_del (isOfType_del h)
      · exact (isOfType_add (isOfType_del (isOfType_delBar h)) (isOfType_delBar (isOfType_del h)))
      · exact isOfType_delBar (isOfType_delBar h)) (by
      rw [Fin.sum_univ_three]
      refine Eq.trans ?_ hd
      exact (add_assoc _ _ _).trans ((congrArg (_ + ·) ((congrArg (· + _) (add_comm _ _)).trans
        (add_assoc _ _ _))).trans (add_assoc _ _ _).symm))
  exact ⟨hz 0, hz 1, hz 2⟩

private theorem eq_zero_of_isOfType {k l : ℕ}
    (f : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k →ₗ[ℂ] TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ l)
    (h : ∀ p q φ, φ.IsOfType J₀ p q → f φ = 0) (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    f φ = 0 := by
  rw [← sum_typeProjection φ, map_sum]
  exact Finset.sum_eq_zero fun pq hpq ↦
    h _ _ _ (isOfType_typeProjection (Finset.mem_antidiagonal.mp hpq) φ)

/-- `∂² = 0` on a complex manifold. -/
theorem del_del {k : ℕ} (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) : (J₀).del ((J₀).del φ) = 0 :=
  eq_zero_of_isOfType ((J₀).del ∘ₗ (J₀).del) (fun _ _ _ h ↦ (squares_of_isOfType h).1) φ

/-- `∂̄² = 0` on a complex manifold. -/
theorem delBar_delBar {k : ℕ} (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (J₀).delBar ((J₀).delBar φ) = 0 :=
  eq_zero_of_isOfType ((J₀).delBar ∘ₗ (J₀).delBar) (fun _ _ _ h ↦ (squares_of_isOfType h).2.2) φ

/-- `∂∂̄ + ∂̄∂ = 0` on a complex manifold. -/
theorem del_delBar_add_delBar_del {k : ℕ} (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (J₀).del ((J₀).delBar φ) + (J₀).delBar ((J₀).del φ) = 0 :=
  eq_zero_of_isOfType ((J₀).del ∘ₗ (J₀).delBar + (J₀).delBar ∘ₗ (J₀).del)
    (fun _ _ _ h ↦ (squares_of_isOfType h).2.1) φ

end ComplexGeometry.FormComparison
