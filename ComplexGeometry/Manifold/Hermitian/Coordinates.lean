module

public import ComplexGeometry.Manifold.Hermitian.Metric
public import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.Differential
public import ComplexGeometry.Sheaf.Comparison.ANNS.Lefschetz.Commutator
public import ANNS.ChapterIII.KahlerCondition
public import ANNS.ChapterIII.RealizeBidegree

/-!
# The coordinate matrix of a Hermitian metric

In linear coordinates on the model space, the fundamental form `ω` of a Hermitian metric is
`i ∑ aⱼₖ dzⱼ ∧ dz̄ₖ` for a positive definite matrix `a`. This gives the metric of the vendored
theory of forms in coordinate displays.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.HermitianMetric
open ANNS.ChapterIII ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.Frame
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.Bidegree.FiberHodge
open ANNS.ChapterIII.Bidegree.WithFrame ANNS.ChapterIII.ComplexGeometry
open ComplexGeometry.ANNSComparison TopologicalSpace HolBundle.Presentation FormComparison
open ANNS.ChapterIII.OneOne
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold ComplexConjugate Matrix

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  (g : HermitianMetric E M) {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

/-- The fundamental form with complex values. -/
def complexFundamentalForm : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (1 + 1) :=
  TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM g.fundamentalForm

theorem complexFundamentalForm_apply (x : M) (v w : E) :
    g.complexFundamentalForm.val x ![v, w] = (g.inner x (Complex.I • v : E) w : ℂ) := by
  rw [complexFundamentalForm, TauCeti.SmoothForm.coe_mapCoeff, TauCeti.RoughForm.mapCoeff_apply]
  exact congrArg Complex.ofReal (g.fundamentalForm_apply x v w)

omit [FiniteDimensional ℂ E] in
/-- A real two-form that is invariant under multiplication by `i` has type `(1, 1)`. -/
theorem isOfType_one_one_of_invariant (θ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℝ 2)
    (hI : ∀ (x : M) (v w : E),
      θ.val x ![(Complex.I • v : E), (Complex.I • w : E)] = θ.val x ![v, w]) :
    (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM θ).IsOfType
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M) 1 1 := by
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M
  refine TauCeti.SmoothForm.isOfType_iff_forall.mpr ⟨rfl, fun x ↦ ?_⟩
  refine ContinuousAlternatingMap.isOfType_iff.mpr ⟨rfl, ContinuousAlternatingMap.ext fun v ↦ ?_⟩
  rw [ContinuousLinearMap.alternatingDerivation_apply, Fin.sum_univ_two]
  let F : E [⋀^Fin 2]→L[ℝ] ℂ := (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM θ).val x
  have hF (a b : E) : F ![a, b] = (θ.val x ![a, b] : ℂ) := by
    change (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM θ).val x ![a, b] = _
    rw [TauCeti.SmoothForm.coe_mapCoeff]
    exact TauCeti.RoughForm.mapCoeff_apply _ _ x _
  let a : E := v 0
  let b : E := v 1
  have h₀ : Function.update v 0 (J.toEndomorphism x (v 0)) = ![(Complex.I • a : E), b] := by
    funext i
    fin_cases i
    · exact TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply x a
    · rfl
  have h₁ : Function.update v 1 (J.toEndomorphism x (v 1)) = ![a, (Complex.I • b : E)] := by
    funext i
    fin_cases i
    · rfl
    · exact TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply x b
  have hs : F ![(Complex.I • a : E), b] + F ![a, (Complex.I • b : E)] = 0 := by
    have h := hI x a (Complex.I • b : E)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul] at h
    have hn : θ.val x ![(Complex.I • a : E), (-b : E)] = -θ.val x ![(Complex.I • a : E), b] := by
      have hu (c : E) : Function.update ![(Complex.I • a : E), b] 1 c =
          ![(Complex.I • a : E), c] := by
        funext i
        fin_cases i <;> rfl
      have h₂ := (θ.val x).map_update_smul ![(Complex.I • a : E), b] 1 (-1 : ℝ) b
      rw [hu, hu, neg_one_smul, neg_one_smul] at h₂
      exact h₂
    rw [hF, hF, ← h, hn]
    push_cast
    ring
  refine (congrArg₂ (fun u w ↦ F u + F w) h₀ h₁).trans (hs.trans ?_)
  rw [sub_self, zero_mul, zero_smul]
  rfl

/-- The fundamental form has type `(1, 1)`. -/
theorem isOfType_complexFundamentalForm : g.complexFundamentalForm.IsOfType J₀ 1 1 :=
  isOfType_one_one_of_invariant g.fundamentalForm fun x v w ↦ by
    rw [g.fundamentalForm_apply, g.fundamentalForm_apply, g.inner_I]

/-- The fundamental form in coordinate displays. -/
def displayFundamentalForm : (trivialData E M e).Form ⊤ 1 1 :=
  (formEquiv e 1 1).symm ⟨g.complexFundamentalForm, g.isOfType_complexFundamentalForm⟩

theorem value_displayFundamentalForm (x : M) :
    value e (g.displayFundamentalForm e) x = g.complexFundamentalForm.val x :=
  congrFun (congrArg (fun φ : typedForms E M 1 1 ↦ φ.val.val)
    ((formEquiv e 1 1).apply_symm_apply _)) x

/-- The coordinates at a point of the fundamental form, in the preferred chart. -/
def pointForm (x : M) : Alg n := Form.point (g.displayFundamentalForm e) (pointDisplay e x) x 0

theorem type_pointForm (x : M) : ofType 1 1 (g.pointForm e x) :=
  Form.point_degree _ (pointDisplay e x) (mem_pointDisplay e (mem_chart_source E x)) trivial 0

theorem realize_pointForm (x : M) (v w : H n) : realize 2 (g.pointForm e x) ![v, w] =
    (g.inner x (Complex.I • e.symm v : E) (e.symm w) : ℂ) := by
  rw [← complexFundamentalForm_apply, ← value_displayFundamentalForm g e]
  change _ = realize 2 (g.pointForm e x) (e ∘ ![e.symm v, e.symm w])
  congr 1
  funext i
  fin_cases i <;> simp

theorem positive_pointForm (x : M) : Fundamental.Positive (g.pointForm e x) := by
  let a := Fundamental.read (g.pointForm e x)
  have ha : ppForm singleRow a = g.pointForm e x := Connection.recover11 (g.type_pointForm e x)
  have hr (v w : H n) : realize11 (g.pointForm e x) ![v, w] =
      (g.inner x (Complex.I • e.symm v : E) (e.symm w) : ℂ) := by
    rw [← realize_pointForm, ← ha, realize_pp]
  refine ⟨⟨a, ha.symm⟩, ?_, fun u hu ↦ ?_⟩
  · have h : barAlg n (g.pointForm e x) = ppForm singleRow aᴴ := by rw [← ha, bar_ppForm]
    rw [h]
    refine realize_injective_of_type (p := 1) (q := 1) (Lefschetz.ppForm_type _)
      (g.type_pointForm e x) (ContinuousAlternatingMap.ext fun v ↦ ?_)
    have hv : v = ![v 0, v 1] := by
      funext i
      fin_cases i <;> rfl
    rw [← h, hv]
    have h₁ : realize 2 (barAlg n (g.pointForm e x)) = realize11 (barAlg n (g.pointForm e x)) := by
      rw [h, realize_pp]
    refine (congrArg (fun φ : Alt n 2 ↦ φ ![v 0, v 1]) h₁).trans ?_
    rw [Connection.realize11_bar (g.type_pointForm e x), hr]
    refine (Complex.conj_ofReal _).trans ?_
    exact (g.realize_pointForm e x _ _).symm
  · have hI : e.symm (Complex.I • u) = Complex.I • e.symm u := map_smul _ _ _
    rw [hr, hI, g.inner_I]
    exact g.pos x (e.symm u) ((map_ne_zero_iff _ e.symm.injective).mpr hu)

/-- An admitted chart with the constant frame. -/
def chartDisplay (d : OpenPartialHomeomorph M (H n)) (hd : (coordinateAtlas E M e).Admits ⟨n, d⟩) :
    (trivialData E M e).Display :=
  (trivialData E M e).display ⟨n, d⟩ hd ((trivialData E M e).localFrame ())

theorem exteriorIn_pointForm (d : OpenPartialHomeomorph M (H n))
    (hd : (coordinateAtlas E M e).Admits ⟨n, d⟩) {z : H n} (hz : z ∈ d.target) :
    (pure E M e).exteriorIn (g.pointForm e) d z =
      evaluate (n := n) (chartDisplay e d hd).domain z
        ((g.displayFundamentalForm e).val ⟨chartDisplay e d hd, le_top⟩ 0) := by
  have hy : d.symm z ∈ (chartDisplay e d hd).base := ⟨d.map_target hz, Set.mem_univ _⟩
  have h := Form.point_change (g.displayFundamentalForm e) (chartDisplay e d hd)
    (pointDisplay e (d.symm z)) hy (mem_pointDisplay e (mem_chart_source E _)) trivial 0
  have hc : (chartDisplay e d hd).coefficient (pointDisplay e (d.symm z)) 0 0 (d.symm z) = 1 :=
    coefficient_pointDisplay e (d.symm z) (d.symm z) (d.symm z)
  rw [Fin.sum_univ_one, hc, one_smul,
    Form.point_eq _ (chartDisplay e d hd) le_top hy] at h
  have hr : (chartDisplay e d hd).e (d.symm z) = z := d.right_inv hz
  rw [hr] at h
  exact h.symm.trans (congrArg (fun z : H n ↦ evaluate (n := n) (chartDisplay e d hd).domain z
    ((g.displayFundamentalForm e).val ⟨chartDisplay e d hd, le_top⟩ 0)) hr)

/-- The Hermitian metric in the vendored theory of forms in coordinate displays. -/
def toFundamental : Fundamental.Metric (pure E M e) :=
  Fundamental.PositiveForm.metric ⟨g.pointForm e, g.positive_pointForm e, fun d hd z hz l ↦ by
    have hD : z ∈ (chartDisplay e d hd).domain := by
      have h := (chartDisplay e d hd).to_domain
        (show d.symm z ∈ (chartDisplay e d hd).base from ⟨d.map_target hz, Set.mem_univ _⟩)
      exact (d.right_inv hz) ▸ h
    refine ((smooth_coordinate ((g.displayFundamentalForm e).val ⟨chartDisplay e d hd, le_top⟩ 0)
      l).contDiffAt ((chartDisplay e d hd).domain.isOpen.mem_nhds hD)).congr_of_eventuallyEq ?_
    filter_upwards [d.open_target.eventually_mem hz] with y hy
    exact congrArg l (g.exteriorIn_pointForm e d hd hy)⟩

/-- The matrix of the metric recovers the fundamental form `i ∑ aⱼₖ dzⱼ ∧ dz̄ₖ`. -/
theorem ppForm_toFundamental (x : M) :
    ppForm singleRow ((g.toFundamental e).val x) = g.pointForm e x :=
  (g.positive_pointForm e x).recover

theorem form_toFundamental (x : M) (v w : E) :
    realize 2 (ppForm singleRow ((g.toFundamental e).val x)) ![e v, e w] =
      (g.fundamentalForm.val x ![v, w] : ℂ) := by
  rw [ppForm_toFundamental, realize_pointForm, fundamentalForm_apply, e.symm_apply_apply,
    e.symm_apply_apply]

theorem toSmoothForm_displayFundamentalForm :
    toSmoothForm e (g.displayFundamentalForm e) = g.complexFundamentalForm :=
  congrArg Subtype.val ((formEquiv e 1 1).apply_symm_apply _)

theorem mextDeriv_complexFundamentalForm :
    TauCeti.mextDerivₗ 𝓘(ℝ, E) 2 g.complexFundamentalForm =
      TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM
        (TauCeti.mextDerivₗ 𝓘(ℝ, E) 2 g.fundamentalForm) :=
  TauCeti.SmoothForm.mextDerivₗ_mapCoeff _ _

theorem isKahler_iff_complex :
    g.IsKahler ↔ ∀ x, TauCeti.mextDeriv g.complexFundamentalForm.val x = 0 := by
  have h := g.mextDeriv_complexFundamentalForm
  have h₀ (x : M) : TauCeti.mextDeriv g.complexFundamentalForm.val x =
      (TauCeti.mextDerivₗ 𝓘(ℝ, E) 2 g.complexFundamentalForm).val x :=
    (congrFun (TauCeti.mextDerivₗ_apply _ _ _) x).symm
  constructor
  · intro hk x
    rw [h₀, h, show TauCeti.mextDerivₗ 𝓘(ℝ, E) 2 g.fundamentalForm = 0 from hk, map_zero]
    rfl
  · intro hk
    refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
    have hx := hk x
    rw [h₀, h, TauCeti.SmoothForm.coe_mapCoeff] at hx
    exact Complex.ofReal_injective
      ((TauCeti.RoughForm.mapCoeff_apply _ _ x v).symm.trans (DFunLike.congr_fun hx v))

/-- **The Kähler condition.** The fundamental form is closed exactly when the coordinate matrices
satisfy the Kähler condition of the vendored theory. -/
theorem isKahler_iff : g.IsKahler ↔ (g.toFundamental e).Kahler := by
  rw [isKahler_iff_complex]
  refine forall_congr' fun x ↦ ?_
  refine Iff.trans ?_ (Fundamental.Metric.at_point_iff (g.toFundamental e) x).symm
  let c := (pure E M e).coord x
  let D : Opens (H n) := (pointDisplay e x).domain
  let w : Local D := coordinateForm e (g.displayFundamentalForm e) x
  have hx : c x ∈ c.target := c.map_source ((pure E M e).mem x)
  have hxD : e (chartAt E x x) ∈ D :=
    (pointDisplay e x).to_domain (mem_pointDisplay e (mem_chart_source E x))
  have hf : NormalCoordinates.form ((pure E M e).matrixIn (g.toFundamental e).val c) =ᶠ[𝓝 (c x)]
      fun z ↦ realize 2 (evaluate D z w) := by
    filter_upwards [c.open_target.eventually_mem hx] with z hz
    have h₁ := (Fundamental.formula_140 (g.toFundamental e) c z).2.2
    have h₂ : (pure E M e).exteriorIn (g.toFundamental e).form.val c z =
        ppForm singleRow ((pure E M e).matrixIn (g.toFundamental e).val c z) :=
      congrFun ((pure E M e).exterior_fundamental _ c) z
    have h₃ : (pure E M e).exteriorIn (g.toFundamental e).form.val c z = evaluate D z w := by
      refine Eq.trans ?_ (g.exteriorIn_pointForm e c ((pure E M e).admitted x) hz)
      exact congrArg (fun f ↦ (pure E M e).exteriorIn f c z)
        (funext fun y ↦ g.ppForm_toFundamental e y)
    rw [← h₁, ← h₃, h₂, realize_pp]
  have hm : TauCeti.mextDeriv g.complexFundamentalForm.val x =
      (extDeriv (fun z ↦ realize (n := n) 2 (evaluate D z w)) (e (chartAt E x x))
        ).compContinuousLinearMap (e.toContinuousLinearMap.restrictScalars ℝ) := by
    rw [← toSmoothForm_displayFundamentalForm g e, extDeriv_realize w hxD]
    exact mextDeriv_toSmoothForm e (g.displayFundamentalForm e) x
  rw [hm, hf.extDeriv_eq]
  constructor
  · intro h
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    have hv := DFunLike.congr_fun h (e.symm ∘ v)
    have he : (e ∘ (e.symm ∘ v)) = v := funext fun i ↦ e.apply_symm_apply (v i)
    refine Eq.trans ?_ hv
    exact congrArg (extDeriv (fun z ↦ realize (n := n) 2 (evaluate D z w)) (e (chartAt E x x)))
      he.symm
  · intro h
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    exact DFunLike.congr_fun h (e ∘ v)

end ComplexGeometry.HermitianMetric
