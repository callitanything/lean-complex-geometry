module

import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.Fiber
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.BaseForm
import ComplexGeometry.Sheaf.Comparison.ANNS.Form.Tangent
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Chart
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Tangent.CoordChange
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas

/-!
# Scalar forms of type `(p, q)` as smooth differential forms

A form with values in the trivial line bundle, given by its columns in coordinate displays, has a
value at each point. This identifies the forms of type `(p, q)` with the smooth complex-valued
differential forms of type `(p, q)`.
-/

public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.FormComparison
open ANNS.ChapterIII ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.Frame
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.Bidegree.FiberHodge
open ANNS.ChapterIII.Bidegree.WithFrame ANNS.ChapterIII.ComplexGeometry
open ComplexGeometry.ANNSComparison TopologicalSpace HolBundle.Presentation
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

section UniverseGeneral

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))

/-- The trivial line bundle in the coordinate atlas. -/
abbrev trivialData := ScalarForm.trivialLine (coordinateAtlas E M e)

variable {E M} in
/-- The preferred chart at a point with the constant frame. -/
@[expose] def pointDisplay (x : M) : (trivialData E M e).Display :=
  (trivialData E M e).display ((coordinateAtlas E M e).chart x)
    ((coordinateAtlas E M e).admits_chart x) ((trivialData E M e).localFrame ())

variable {E M}

theorem mem_pointDisplay {x y : M} (h : y ∈ (chartAt E x).source) :
    y ∈ (pointDisplay e x).base :=
  ⟨by
    change y ∈ ((chartAt E x).transHomeomorph e.toHomeomorph).source
    rwa [OpenPartialHomeomorph.transHomeomorph_source], Set.mem_univ y⟩

theorem mem_source_of_mem {x y : M} (h : y ∈ (pointDisplay e x).base) :
    y ∈ (chartAt E x).source := by
  have h' : y ∈ ((chartAt E x).transHomeomorph e.toHomeomorph).source := h.1
  rwa [OpenPartialHomeomorph.transHomeomorph_source] at h'

variable {U : Opens M} {p q : ℕ}

omit [FiniteDimensional ℂ E] in
/-- The complex tangent coordinate change undoes the real one in the opposite direction. -/
theorem tangentCoordChange_cancel {x y : M} (hy : y ∈ (chartAt E x).source) (u : E) :
    tangentCoordChange 𝓘(ℂ, E) y x y (tangentCoordChange 𝓘(ℝ, E) x y y u) = u := by
  rw [TauCeti.tangentCoordChange_modelWithCornersSelf_restrictScalars_apply ℝ (𝕜' := ℂ)
    ⟨hy, mem_chart_source E y⟩ u]
  exact TauCeti.tangentCoordChange_tangentCoordChange (by rwa [extChartAt_source])
    (mem_extChartAt_source y) u

/-- The alternating form at a point of a form of type `(p, q)`, read in the preferred chart at that
point. It is meaningful only on the domain of the form and is zero elsewhere. -/
@[expose] def value (v : (trivialData E M e).Form U p q) (x : M) : E [⋀^Fin (p + q)]→L[ℝ] ℂ :=
  (realize (n := n) (p + q) (Form.point v (pointDisplay e x) x 0)).compContinuousLinearMap
    (e.toContinuousLinearMap.restrictScalars ℝ)

theorem coefficient_pointDisplay (x y z : M) :
    (pointDisplay e x).coefficient (pointDisplay e y) 0 0 z = 1 := by
  change ((trivialData E M e).localFrame ()).read z
    (((trivialData E M e).localFrame ()).write z (Pi.single 0 1)) 0 = 1
  rw [((trivialData E M e).localFrame ()).read_write (Set.mem_univ z), Pi.single_eq_same]

theorem value_add (v w : (trivialData E M e).Form U p q) (x : M) :
    value e (v + w) x = value e v x + value e w x := by
  have h : Form.point (v + w) (pointDisplay e x) x 0 =
      Form.point v (pointDisplay e x) x 0 + Form.point w (pointDisplay e x) x 0 := map_add _ _ _
  rw [value, h, map_add]
  rfl

theorem value_smul (c : ℂ) (v : (trivialData E M e).Form U p q) (x : M) :
    value e (c • v) x = c • value e v x := by
  have h : Form.point (c • v) (pointDisplay e x) x 0 =
      c • Form.point v (pointDisplay e x) x 0 :=
    (evaluate ((pointDisplay e x).cut U).domain ((pointDisplay e x).e x)).map_smul c _
  rw [value, h, map_smul]
  rfl

/-- The value read in the chart of another point. -/
theorem value_eq (v : (trivialData E M e).Form U p q) {x y : M} (hy : y ∈ (chartAt E x).source)
    (hu : y ∈ U) (w : Fin (p + q) → E) : value e v y w =
      realize (n := n) (p + q) (Form.point v (pointDisplay e x) y 0)
        fun i ↦ e (tangentCoordChange 𝓘(ℂ, E) y x y (w i)) := by
  have h := Form.point_change v (pointDisplay e y) (pointDisplay e x)
    (mem_pointDisplay e (mem_chart_source E y)) (mem_pointDisplay e hy) hu 0
  rw [Fin.sum_univ_one, coefficient_pointDisplay, one_smul] at h
  rw [value, ContinuousAlternatingMap.compContinuousLinearMap_apply, h]
  refine (realize_pull (n := n) (m := n) (fderiv ℂ ((pointDisplay e y).coords (pointDisplay e x))
    ((pointDisplay e y).e y)) _ _).symm.trans ?_
  refine congrArg _ (funext fun i ↦ ?_)
  exact (velocity_eq E M e y x y (e (w i))).trans (by rw [e.symm_apply_apply])

/-- Forms with the same values are equal. -/
theorem value_injective {v v' : (trivialData E M e).Form U p q}
    (h : ∀ x ∈ U, value e v x = value e v' x) : v = v' := by
  refine Form.point_ext fun a x hx hu i ↦ ?_
  have hx' := mem_pointDisplay e (mem_chart_source E x)
  rw [Form.point_change v a (pointDisplay e x) hx hx' hu i,
    Form.point_change v' a (pointDisplay e x) hx hx' hu i]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : Form.point v (pointDisplay e x) x j = Form.point v' (pointDisplay e x) x j := by
    rw [Subsingleton.elim j 0]
    refine realize_injective_of_type (n := n) (Form.point_degree v _ hx' hu 0)
      (Form.point_degree v' _ hx' hu 0) (ContinuousAlternatingMap.ext fun w ↦ ?_)
    have hw := congrArg (fun φ : E [⋀^Fin (p + q)]→L[ℝ] ℂ ↦ φ (e.symm ∘ w)) (h x hu)
    simpa [value, Function.comp_def] using hw
  rw [hj]

end UniverseGeneral

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable {E M} {U : Opens M} {p q : ℕ}

omit [FiniteDimensional ℂ E] in
/-- The form of an element of type `(p, q)` on a tangent space has type `(p, q)`. -/
theorem isOfType_comp {k : ℕ} (hk : p + q = k) {w : Alg n} (hw : ofType p q w) (x : M) :
    ((realize (n := n) k w).compContinuousLinearMap
      (e.toContinuousLinearMap.restrictScalars ℝ)).IsOfType
        ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) p q := by
  subst hk
  refine ContinuousAlternatingMap.isOfType_iff.mpr ⟨rfl, ?_⟩
  have hc := ContinuousLinearMap.alternatingDerivation_compContinuousLinearMap
    (J := mulI n) (K := TauCeti.SmoothAlmostComplexStructure.toEndomorphism
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M) x)
    (f := e.toContinuousLinearMap.restrictScalars ℝ) (fun w : E ↦ by
      have hJ : TauCeti.SmoothAlmostComplexStructure.toEndomorphism
          (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M) x w = (Complex.I • w : E) :=
        TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply x w
      exact (e.map_smul Complex.I w).symm.trans (congrArg e hJ.symm))
    (realize (n := n) (p + q) w)
  refine hc.trans ?_
  rw [(ContinuousAlternatingMap.isOfType_iff.mp (isOfType_realize hw)).2]
  rfl

/-- The value of a form of type `(p, q)` has type `(p, q)`. -/
theorem isOfType_value (v : (trivialData E M e).Form U p q) {x : M} (hx : x ∈ U) :
    (value e v x).IsOfType (((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M)
      ).toEndomorphism x) p q :=
  isOfType_comp e rfl
    (Form.point_degree v (pointDisplay e x) (mem_pointDisplay e (mem_chart_source E x)) hx 0) x

variable (E M) in
/-- The linear coefficient of a form read in one chart is smooth. -/
theorem contMDiffAt_point (v : (trivialData E M e).Form ⊤ p q) (x : M)
    (d : Alg n →ₗ[ℂ] ℂ) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (fun y ↦ d (Form.point v (pointDisplay e x) y 0)) x := by
  let a := pointDisplay e x
  have hx : x ∈ a.base := mem_pointDisplay e (mem_chart_source E x)
  let w : Local a.domain := v.val ⟨a, le_top⟩ 0
  have hd : ContDiffAt ℝ ∞ (fun z : H n ↦ d (evaluate (n := n) a.domain z w))
      (e (chartAt E x x)) :=
    (smooth_coordinate w d).contDiffAt (a.domain.isOpen.mem_nhds (a.to_domain hx))
  have he : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, H n) ∞ (fun y ↦ e (chartAt E x y)) x :=
    (e.toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff.contMDiffAt.comp x
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source E x))
  refine (hd.contMDiffAt.comp (x := x) (f := fun y ↦ (e (chartAt E x y) : H n)) he
    ).congr_of_eventuallyEq ?_
  filter_upwards [a.base.isOpen.eventually_mem hx] with y hy
  exact congrArg d (Form.point_eq v a le_top hy 0)

theorem isSmoothForm_value (v : (trivialData E M e).Form ⊤ p q) :
    TauCeti.IsSmoothForm 𝓘(ℝ, E) ∞
      (fun x ↦ value e v x : TauCeti.RoughForm 𝓘(ℝ, E) M ℂ (p + q)) := by
  rw [TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x w
  let d : Alg n →ₗ[ℂ] ℂ := evaluate fun i ↦ e (w i)
  refine (contMDiffAt_point E M e v x d).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E x).open_source.eventually_mem (mem_chart_source E x)] with y hy
  let T := (Bundle.Trivialization.symmL ℝ
    (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type) x) y)
  have hT (u : E) : tangentCoordChange 𝓘(ℂ, E) y x y (T u) = u := by
    have h : T u = tangentCoordChange 𝓘(ℝ, E) x y y u :=
      DFunLike.congr_fun (TangentBundle.symmL_trivializationAt_eq_core
        (I := 𝓘(ℝ, E)) (𝕜 := ℝ) hy) u
    rw [h, tangentCoordChange_cancel hy]
  refine (value_eq e v hy trivial fun i ↦ T (w i)).trans ?_
  rw [realize_apply]
  exact congrArg (fun u : Fin (p + q) → H n ↦ evaluate u (Form.point v (pointDisplay e x) y 0))
    (funext fun i ↦ congrArg e (hT (w i)))

/-- A form of type `(p, q)` as a smooth differential form. -/
@[expose] def toSmoothForm (v : (trivialData E M e).Form ⊤ p q) :
    TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (p + q) :=
  ⟨fun x ↦ value e v x, (isSmoothForm_value e v).mem_smoothBundleForms⟩

section Inverse

variable {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (p + q)}
  (hφ : φ.IsOfType (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M) p q) (x : M)

include hφ in
/-- A form on the domain of a chart with the values of a given smooth form. -/
theorem exists_local_form : ∃ v : (trivialData E M e).Form (pointDisplay e x).base p q,
    ∀ y ∈ (pointDisplay e x).base, value e v y = φ.val y := by
  let a := pointDisplay e x
  let D : Opens (H n) := a.domain
  let c := chartAt E x
  -- the form in the coordinates of the chart
  let ψ (z : H n) : Alt n (p + q) :=
    (TauCeti.RoughForm.inChartAt φ.val x (e.symm z)).compContinuousLinearMap
      (e.symm.toContinuousLinearMap.restrictScalars ℝ)
  have hψ (d : Alg n →ₗ[ℂ] ℂ) : ContDiffOn ℝ ∞ (fun z ↦ d (encode (ψ z))) D := by
    have hz₀ {z : H n} (hz : z ∈ D) : e.symm z ∈ (extChartAt 𝓘(ℝ, E) x).target := by
      have h : z ∈ (c.transHomeomorph e.toHomeomorph).target := hz.1
      simpa [c] using h
    have hs (u : Fin (p + q) → H n) : ContDiffOn ℝ ∞ (fun z ↦ ψ z u) D := by
      intro z hz
      let y := (extChartAt 𝓘(ℝ, E) x).symm (e.symm z)
      have : IsManifold 𝓘(ℝ, E) (∞ + 1) M := inferInstanceAs (IsManifold 𝓘(ℝ, E) ∞ M)
      have h₁ := TauCeti.RoughForm.contDiffWithinAt_inChartAt_of_contDiffWithinAt_inChartAt
        (n := ∞) (I := 𝓘(ℝ, E)) φ.val (α := x) (β := y) (hz₀ hz) (mem_extChartAt_source y)
          (φ.isSmoothForm.contDiffWithinAt_inChartAt_self y)
      rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h₁
      have h₂ : ContDiffAt ℝ ∞ (fun t : E ↦
          TauCeti.RoughForm.inChartAt φ.val x t (e.symm ∘ u)) (e.symm z) :=
        (ContinuousAlternatingMap.apply ℝ E ℂ (e.symm ∘ u)).contDiff.contDiffAt.comp _ h₁
      exact (h₂.comp z (e.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffAt
        ).contDiffWithinAt
    have hsum (z : H n) : d (encode (ψ z)) =
        ∑ s : RealIndex n (p + q), ψ z (paired n ∘ subtuple s) * d (realWord s) := by
      rw [encode, map_sum]
      exact Finset.sum_congr rfl fun s _ ↦ map_smul _ _ _
    simp only [hsum]
    exact ContDiffOn.sum fun s _ ↦ (hs _).mul contDiffOn_const
  obtain ⟨w, hw⟩ := (scalarTable D).vector (fun z ↦ encode (ψ z.val)) fun d ↦
    ⟨ofSmooth (Ω := D) (fun z ↦ d (encode (ψ z))) (hψ d), fun z ↦
      (ofSmooth_eq (Ω := D) _ (hψ d) z.property).eq_of_nhds⟩
  have hcoord {y : M} (hs : y ∈ c.source) (u : Fin (p + q) → E) : ψ (e (c y)) (e ∘ u) =
      φ.val y fun i ↦ tangentCoordChange 𝓘(ℝ, E) x y y (u i) := by
    have h := TauCeti.RoughForm.inChartAt_chart_apply (I := 𝓘(ℝ, E)) φ.val x
      (x := y) (by rwa [extChartAt_source]) u
    refine Eq.trans ?_ h
    change TauCeti.RoughForm.inChartAt φ.val x (e.symm (e (c y))) (fun i ↦ e.symm (e (u i))) = _
    simp only [e.symm_apply_apply]
    rfl
  have ht (z : H n) (hz : z ∈ D) : ofType p q (encode (ψ z)) := by
    refine ofType_encode (ContinuousAlternatingMap.isOfType_iff.mpr ⟨rfl, ?_⟩)
    let y := c.symm (e.symm z)
    have hzt : e.symm z ∈ c.target := by
      have h : z ∈ (c.transHomeomorph e.toHomeomorph).target := hz.1
      simpa using h
    have hs : y ∈ c.source := c.map_target hzt
    let T : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) x y y
    have hψz : ψ z = ContinuousAlternatingMap.compContinuousLinearMap
        (φ.val y : E [⋀^Fin (p + q)]→L[ℝ] ℂ)
        (T ∘L e.symm.toContinuousLinearMap.restrictScalars ℝ) := by
      refine ContinuousAlternatingMap.ext fun u ↦ ?_
      have h := hcoord hs (e.symm ∘ u)
      have hzy : e (c y) = z := by rw [c.right_inv hzt, e.apply_symm_apply]
      rw [hzy] at h
      refine Eq.trans ?_ h
      exact congrArg (ψ z) (funext fun i ↦ (e.apply_symm_apply (u i)).symm)
    have hT (u : E) : T (Complex.I • u) = Complex.I • T u := by
      have h (w : E) := TauCeti.tangentCoordChange_modelWithCornersSelf_restrictScalars_apply ℝ
        (𝕜' := ℂ) (x := x) (y := y) (z := y) ⟨hs, mem_chart_source E y⟩ w
      change tangentCoordChange 𝓘(ℝ, E) x y y _ = Complex.I • tangentCoordChange 𝓘(ℝ, E) x y y u
      rw [h, h, map_smul]
    have hy := ContinuousAlternatingMap.isOfType_iff.mp (hφ.apply y)
    rw [hψz, ContinuousLinearMap.alternatingDerivation_compContinuousLinearMap
      (J := TauCeti.SmoothAlmostComplexStructure.toEndomorphism
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M) y) (fun u : H n ↦ ?_), hy.2]
    · rfl
    · refine (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply y _).trans ?_
      refine (hT _).symm.trans (congrArg T ?_)
      exact (e.symm.map_smul Complex.I u).symm
  let v : (trivialData E M e).Form a.base p q := a.assemble (fun _ ↦ w) fun _ ↦
    type_of_evaluate fun z hz ↦ by
      have h : evaluate (n := n) D z w = encode (ψ z) := hw ⟨z, hz⟩
      change ofType (n := n) p q (evaluate (n := n) D z w)
      rw [h]
      exact ht z hz
  refine ⟨v, fun y hy ↦ ContinuousAlternatingMap.ext fun u ↦ ?_⟩
  have hs : y ∈ c.source := mem_source_of_mem e hy
  have hp : Form.point v a y 0 = encode (ψ (e (c y))) := by
    refine (Form.point_eq v a le_rfl hy 0).trans ?_
    have hv : v.val ⟨a, le_rfl⟩ = fun _ ↦ w := a.assemble_column _ _
    rw [hv]
    exact hw ⟨a.e y, a.to_domain hy⟩
  refine (value_eq e v hs hy u).trans ?_
  have hr : realize (n := n) (p + q) (Form.point v a y 0) = ψ (e (c y)) := by
    rw [hp, realize_encode]
  refine (congrArg (fun r : Alt n (p + q) ↦ r fun i ↦ e (tangentCoordChange 𝓘(ℂ, E) y x y (u i)))
    hr).trans ((hcoord hs fun i ↦ tangentCoordChange 𝓘(ℂ, E) y x y (u i)).trans ?_)
  refine congrArg _ (funext fun i ↦ ?_)
  have h₁ := TauCeti.tangentCoordChange_modelWithCornersSelf_restrictScalars_apply ℝ
    (𝕜' := ℂ) (x := y) (y := x) (z := y) ⟨mem_chart_source E y, hs⟩ (u i)
  rw [← h₁]
  exact TauCeti.tangentCoordChange_tangentCoordChange (mem_extChartAt_source y)
    (by rwa [extChartAt_source]) (u i)

theorem value_restrictForm {T : Opens M} (h : T ≤ U) (v : (trivialData E M e).Form U p q)
    {y : M} (hy : y ∈ T) :
    value e ((trivialData E M e).restrictForm p q h v) y = value e v y := by
  rw [value, value, Form.point_restrict v _ h (mem_pointDisplay e (mem_chart_source E y)) hy]

include hφ in
/-- Every smooth form of type `(p, q)` comes from a form in coordinate displays. -/
theorem exists_toSmoothForm_eq : ∃ v : (trivialData E M e).Form ⊤ p q, toSmoothForm e v = φ := by
  choose f hf using exists_local_form e hφ
  let Q (x : M) : Opens M := (pointDisplay e x).base
  have ha : Form.Agrees Q f := fun x y ↦ value_injective e fun z hz ↦ by
    rw [value_restrictForm e _ _ hz, value_restrictForm e _ _ hz, hf x z hz.1, hf y z hz.2]
  obtain ⟨v, hv, -⟩ := Form.glue Q f ha
  have ht : (⊤ : Opens M) ≤ iSup Q := fun x _ ↦
    Opens.mem_iSup.mpr ⟨x, mem_pointDisplay e (mem_chart_source E x)⟩
  refine ⟨(trivialData E M e).restrictForm p q ht v, Subtype.ext (funext fun x ↦ ?_)⟩
  have hx := mem_pointDisplay e (mem_chart_source E x)
  refine (value_restrictForm e ht v trivial).trans ?_
  rw [← value_restrictForm e (le_iSup Q x) v hx, hv x]
  exact hf x x hx

end Inverse

theorem isOfType_toSmoothForm (v : (trivialData E M e).Form ⊤ p q) : (toSmoothForm e v).IsOfType
    (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M) p q :=
  TauCeti.SmoothForm.isOfType_iff_forall.mpr ⟨rfl, fun _ ↦ isOfType_value e v trivial⟩

omit [FiniteDimensional ℂ E] in
theorem isOfType_add {k : ℕ} {φ ψ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k}
    (h : φ.IsOfType (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M) p q)
    (h' : ψ.IsOfType (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M) p q) :
    (φ + ψ).IsOfType (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M) p q :=
  TauCeti.SmoothForm.isOfType_iff.mpr ⟨h.add_eq, by
    rw [map_add, (TauCeti.SmoothForm.isOfType_iff.mp h).2,
      (TauCeti.SmoothForm.isOfType_iff.mp h').2, smul_add]⟩

variable (E M p q) in
/-- The smooth complex-valued forms of type `(p, q)`. -/
@[expose] def typedForms : Submodule ℂ (TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (p + q)) where
  carrier := {φ | φ.IsOfType (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M) p q}
  zero_mem' := TauCeti.SmoothForm.isOfType_zero_iff.mpr rfl
  add_mem' h h' := isOfType_add h h'
  smul_mem' c φ h := TauCeti.SmoothForm.isOfType_iff.mpr ⟨rfl, by
    rw [map_smul, (TauCeti.SmoothForm.isOfType_iff.mp h).2, smul_comm]⟩

omit [FiniteDimensional ℂ E] in
-- Instance search does not find this group structure through the definition of smooth forms.
instance : AddCommGroup (typedForms E M p q) := Submodule.addCommGroup (typedForms E M p q)

variable (p q) in
/-- **Forms in coordinate displays and smooth forms.** The forms of type `(p, q)` with values in the
trivial line bundle are the smooth complex-valued forms of type `(p, q)`. -/
@[expose] def formEquiv : (trivialData E M e).Form ⊤ p q ≃ₗ[ℂ] typedForms E M p q :=
  LinearEquiv.ofBijective
    { toFun := fun v ↦ ⟨toSmoothForm e v, isOfType_toSmoothForm e v⟩
      map_add' := fun v w ↦ Subtype.ext (Subtype.ext (funext fun x ↦ value_add e v w x))
      map_smul' := fun c v ↦ Subtype.ext (Subtype.ext (funext fun x ↦ value_smul e c v x)) }
    ⟨fun v w h ↦ value_injective e fun x _ ↦
      congrFun (congrArg (fun φ : typedForms E M p q ↦ φ.val.val) h) x, fun φ ↦ by
        obtain ⟨v, hv⟩ := exists_toSmoothForm_eq e φ.property
        exact ⟨v, Subtype.ext hv⟩⟩

end ComplexGeometry.FormComparison
