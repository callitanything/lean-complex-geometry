module

public import ComplexGeometry.Manifold.Hermitian.CoordinatesBasic
import ComplexGeometry.Manifold.Hermitian.CoordinatesInternal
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

public section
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
  (g : HermitianMetric E M)

local notation "𝐞" => modelCoordinates E
local notation "𝐧" => Module.finrank ℂ E

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

/-- The fundamental form in the fixed linear coordinates. -/
@[expose] def displayFundamentalForm : (trivialData E M 𝐞).Form ⊤ 1 1 :=
  (formEquiv 𝐞 1 1).symm ⟨g.complexFundamentalForm, g.isOfType_complexFundamentalForm⟩

theorem value_displayFundamentalForm (x : M) :
    value 𝐞 g.displayFundamentalForm x = g.complexFundamentalForm.val x :=
  g.value_displayFundamentalFormInCoordinates 𝐞 x

/-- The coordinates at a point of the fundamental form, in the preferred chart. -/
@[expose] def pointForm (x : M) : Alg 𝐧 :=
  Form.point g.displayFundamentalForm (pointDisplay 𝐞 x) x 0

theorem type_pointForm (x : M) : ofType 1 1 (g.pointForm x) :=
  g.type_pointFormInCoordinates 𝐞 x

private theorem realize_pointForm (x : M) (v w : H 𝐧) : realize 2 (g.pointForm x) ![v, w] =
    (g.inner x (Complex.I • (𝐞).symm v : E) ((𝐞).symm w) : ℂ) :=
  g.realize_pointFormInCoordinates 𝐞 x v w

private theorem positive_pointForm (x : M) : Fundamental.Positive (g.pointForm x) :=
  g.positive_pointFormInCoordinates 𝐞 x

/-- An admitted chart with the constant frame. -/
@[expose] def chartDisplay (d : OpenPartialHomeomorph M (H 𝐧)) (hd : (coordinateAtlas E M 𝐞).Admits ⟨𝐧, d⟩) :
    (trivialData E M 𝐞).Display :=
  (trivialData E M 𝐞).display ⟨𝐧, d⟩ hd ((trivialData E M 𝐞).localFrame ())

private theorem exteriorIn_pointForm (d : OpenPartialHomeomorph M (H 𝐧))
    (hd : (coordinateAtlas E M 𝐞).Admits ⟨𝐧, d⟩) {z : H 𝐧} (hz : z ∈ d.target) :
    (pure E M 𝐞).exteriorIn g.pointForm d z =
      evaluate (n := 𝐧) (chartDisplay d hd).domain z
        ((g.displayFundamentalForm).val ⟨chartDisplay d hd, le_top⟩ 0) :=
  g.exteriorIn_pointFormInCoordinates 𝐞 d hd hz

/-- The Hermitian metric in the coordinate presentation. -/
def toFundamental : Fundamental.Metric (pure E M 𝐞) := g.toFundamentalInCoordinates 𝐞

/-- The matrix of the metric recovers the fundamental form `i ∑ aⱼₖ dzⱼ ∧ dz̄ₖ`. -/
theorem ppForm_toFundamental (x : M) :
    ppForm singleRow ((g.toFundamental).val x) = g.pointForm x :=
  (g.positive_pointForm x).recover

theorem form_toFundamental (x : M) (v w : E) :
    realize 2 (ppForm singleRow ((g.toFundamental).val x)) ![𝐞 v, 𝐞 w] =
      (g.fundamentalForm.val x ![v, w] : ℂ) := by
  rw [ppForm_toFundamental, realize_pointForm, fundamentalForm_apply, (𝐞).symm_apply_apply,
    (𝐞).symm_apply_apply]

private theorem toSmoothForm_displayFundamentalForm :
    toSmoothForm 𝐞 g.displayFundamentalForm = g.complexFundamentalForm :=
  congrArg Subtype.val ((formEquiv 𝐞 1 1).apply_symm_apply _)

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
theorem isKahler_iff : g.IsKahler ↔ (g.toFundamental).Kahler := by
  rw [isKahler_iff_complex]
  refine forall_congr' fun x ↦ ?_
  refine Iff.trans ?_ (Fundamental.Metric.at_point_iff g.toFundamental x).symm
  let c := (pure E M 𝐞).coord x
  let D : Opens (H 𝐧) := (pointDisplay 𝐞 x).domain
  let w : Local D := coordinateForm 𝐞 g.displayFundamentalForm x
  have hx : c x ∈ c.target := c.map_source ((pure E M 𝐞).mem x)
  have hxD : 𝐞 (chartAt E x x) ∈ D :=
    (pointDisplay 𝐞 x).to_domain (mem_pointDisplay 𝐞 (mem_chart_source E x))
  have hf : NormalCoordinates.form ((pure E M 𝐞).matrixIn (g.toFundamental).val c) =ᶠ[𝓝 (c x)]
      fun z ↦ realize 2 (evaluate D z w) := by
    filter_upwards [c.open_target.eventually_mem hx] with z hz
    have h₁ := (Fundamental.formula_140 g.toFundamental c z).2.2
    have h₂ : (pure E M 𝐞).exteriorIn (g.toFundamental).form.val c z =
        ppForm singleRow ((pure E M 𝐞).matrixIn (g.toFundamental).val c z) :=
      congrFun ((pure E M 𝐞).exterior_fundamental _ c) z
    have h₃ : (pure E M 𝐞).exteriorIn (g.toFundamental).form.val c z = evaluate D z w := by
      refine Eq.trans ?_ (g.exteriorIn_pointForm c ((pure E M 𝐞).admitted x) hz)
      exact congrArg (fun f ↦ (pure E M 𝐞).exteriorIn f c z)
        (funext fun y ↦ g.ppForm_toFundamental y)
    rw [← h₁, ← h₃, h₂, realize_pp]
  have hm : TauCeti.mextDeriv g.complexFundamentalForm.val x =
      (extDeriv (fun z ↦ realize (n := 𝐧) 2 (evaluate D z w)) (𝐞 (chartAt E x x))
        ).compContinuousLinearMap ((𝐞).toContinuousLinearMap.restrictScalars ℝ) := by
    rw [← toSmoothForm_displayFundamentalForm g, extDeriv_realize w hxD]
    exact mextDeriv_toSmoothForm 𝐞 g.displayFundamentalForm x
  rw [hm, hf.extDeriv_eq]
  constructor
  · intro h
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    have hv := DFunLike.congr_fun h ((𝐞).symm ∘ v)
    have he : (𝐞 ∘ ((𝐞).symm ∘ v)) = v := funext fun i ↦ (𝐞).apply_symm_apply (v i)
    refine Eq.trans ?_ hv
    exact congrArg (extDeriv (fun z ↦ realize (n := 𝐧) 2 (evaluate D z w)) (𝐞 (chartAt E x x)))
      he.symm
  · intro h
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    exact DFunLike.congr_fun h (𝐞 ∘ v)

end ComplexGeometry.HermitianMetric
