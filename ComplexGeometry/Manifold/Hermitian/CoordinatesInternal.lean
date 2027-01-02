module

public import ComplexGeometry.Manifold.Hermitian.CoordinatesBasic
public import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.Global
import ComplexGeometry.Sheaf.Comparison.ANNS.Lefschetz.Commutator

/-! # Internal coordinate presentation of a Hermitian metric -/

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

section ArbitraryCoordinates

variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))

/-- The fundamental form in coordinate displays. -/
@[expose] def displayFundamentalFormInCoordinates : (trivialData E M e).Form ⊤ 1 1 :=
  (formEquiv e 1 1).symm ⟨g.complexFundamentalForm, g.isOfType_complexFundamentalForm⟩

/-- The displayed fundamental form has the same value as the coordinate-free form. -/
theorem value_displayFundamentalFormInCoordinates (x : M) :
    value e (g.displayFundamentalFormInCoordinates e) x = g.complexFundamentalForm.val x :=
  congrFun (congrArg (fun φ : typedForms E M 1 1 ↦ φ.val.val)
    ((formEquiv e 1 1).apply_symm_apply _)) x

/-- The coordinates at a point of the fundamental form, in the preferred chart. -/
@[expose] def pointFormInCoordinates (x : M) : Alg n := Form.point (g.displayFundamentalFormInCoordinates e) (pointDisplay e x) x 0

/-- The coordinate expression of the fundamental form has type `(1, 1)`. -/
theorem type_pointFormInCoordinates (x : M) : ofType 1 1 (g.pointFormInCoordinates e x) :=
  Form.point_degree _ (pointDisplay e x) (mem_pointDisplay e (mem_chart_source E x)) trivial 0

/-- The coordinate expression evaluates to the metric fundamental form. -/
theorem realize_pointFormInCoordinates (x : M) (v w : H n) : realize 2 (g.pointFormInCoordinates e x) ![v, w] =
    (g.inner x (Complex.I • e.symm v : E) (e.symm w) : ℂ) := by
  rw [← complexFundamentalForm_apply, ← value_displayFundamentalFormInCoordinates g e]
  change _ = realize 2 (g.pointFormInCoordinates e x) (e ∘ ![e.symm v, e.symm w])
  congr 1
  funext i
  fin_cases i <;> simp

/-- The coordinate expression of the fundamental form is positive. -/
theorem positive_pointFormInCoordinates (x : M) : Fundamental.Positive (g.pointFormInCoordinates e x) := by
  let a := Fundamental.read (g.pointFormInCoordinates e x)
  have ha : ppForm singleRow a = g.pointFormInCoordinates e x := Connection.recover11 (g.type_pointFormInCoordinates e x)
  have hr (v w : H n) : realize11 (g.pointFormInCoordinates e x) ![v, w] =
      (g.inner x (Complex.I • e.symm v : E) (e.symm w) : ℂ) := by
    rw [← realize_pointFormInCoordinates, ← ha, realize_pp]
  refine ⟨⟨a, ha.symm⟩, ?_, fun u hu ↦ ?_⟩
  · have h : barAlg n (g.pointFormInCoordinates e x) = ppForm singleRow aᴴ := by rw [← ha, bar_ppForm]
    rw [h]
    refine realize_injective_of_type (p := 1) (q := 1) (Lefschetz.ppForm_type _)
      (g.type_pointFormInCoordinates e x) (ContinuousAlternatingMap.ext fun v ↦ ?_)
    have hv : v = ![v 0, v 1] := by
      funext i
      fin_cases i <;> rfl
    rw [← h, hv]
    have h₁ : realize 2 (barAlg n (g.pointFormInCoordinates e x)) = realize11 (barAlg n (g.pointFormInCoordinates e x)) := by
      rw [h, realize_pp]
    refine (congrArg (fun φ : Alt n 2 ↦ φ ![v 0, v 1]) h₁).trans ?_
    rw [Connection.realize11_bar (g.type_pointFormInCoordinates e x), hr]
    refine (Complex.conj_ofReal _).trans ?_
    exact (g.realize_pointFormInCoordinates e x _ _).symm
  · have hI : e.symm (Complex.I • u) = Complex.I • e.symm u := map_smul _ _ _
    rw [hr, hI, g.inner_I]
    exact g.pos x (e.symm u) ((map_ne_zero_iff _ e.symm.injective).mpr hu)

/-- An admitted chart with the constant frame. -/
@[expose] def chartDisplayInCoordinates (d : OpenPartialHomeomorph M (H n)) (hd : (coordinateAtlas E M e).Admits ⟨n, d⟩) :
    (trivialData E M e).Display :=
  (trivialData E M e).display ⟨n, d⟩ hd ((trivialData E M e).localFrame ())

/-- In an admitted chart the pointwise form agrees with the displayed coefficients. -/
theorem exteriorIn_pointFormInCoordinates (d : OpenPartialHomeomorph M (H n))
    (hd : (coordinateAtlas E M e).Admits ⟨n, d⟩) {z : H n} (hz : z ∈ d.target) :
    (pure E M e).exteriorIn (g.pointFormInCoordinates e) d z =
      evaluate (n := n) (chartDisplayInCoordinates e d hd).domain z
        ((g.displayFundamentalFormInCoordinates e).val ⟨chartDisplayInCoordinates e d hd, le_top⟩ 0) := by
  have hy : d.symm z ∈ (chartDisplayInCoordinates e d hd).base := ⟨d.map_target hz, Set.mem_univ _⟩
  have h := Form.point_change (g.displayFundamentalFormInCoordinates e) (chartDisplayInCoordinates e d hd)
    (pointDisplay e (d.symm z)) hy (mem_pointDisplay e (mem_chart_source E _)) trivial 0
  have hc : (chartDisplayInCoordinates e d hd).coefficient (pointDisplay e (d.symm z)) 0 0 (d.symm z) = 1 :=
    coefficient_pointDisplay e (d.symm z) (d.symm z) (d.symm z)
  rw [Fin.sum_univ_one, hc, one_smul,
    Form.point_eq _ (chartDisplayInCoordinates e d hd) le_top hy] at h
  have hr : (chartDisplayInCoordinates e d hd).e (d.symm z) = z := d.right_inv hz
  rw [hr] at h
  exact h.symm.trans (congrArg (fun z : H n ↦ evaluate (n := n) (chartDisplayInCoordinates e d hd).domain z
    ((g.displayFundamentalFormInCoordinates e).val ⟨chartDisplayInCoordinates e d hd, le_top⟩ 0)) hr)

/-- The Hermitian metric in the vendored theory of forms in coordinate displays. -/
@[expose] def toFundamentalInCoordinates : Fundamental.Metric (pure E M e) :=
  Fundamental.PositiveForm.metric ⟨g.pointFormInCoordinates e, g.positive_pointFormInCoordinates e, fun d hd z hz l ↦ by
    have hD : z ∈ (chartDisplayInCoordinates e d hd).domain := by
      have h := (chartDisplayInCoordinates e d hd).to_domain
        (show d.symm z ∈ (chartDisplayInCoordinates e d hd).base from ⟨d.map_target hz, Set.mem_univ _⟩)
      exact (d.right_inv hz) ▸ h
    refine ((smooth_coordinate ((g.displayFundamentalFormInCoordinates e).val ⟨chartDisplayInCoordinates e d hd, le_top⟩ 0)
      l).contDiffAt ((chartDisplayInCoordinates e d hd).domain.isOpen.mem_nhds hD)).congr_of_eventuallyEq ?_
    filter_upwards [d.open_target.eventually_mem hz] with y hy
    exact congrArg l (g.exteriorIn_pointFormInCoordinates e d hd hy)⟩

end ArbitraryCoordinates

end ComplexGeometry.HermitianMetric
