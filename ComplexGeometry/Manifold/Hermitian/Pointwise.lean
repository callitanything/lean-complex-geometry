module

public import ComplexGeometry.Manifold.Hermitian.InnerProduct
public import ComplexGeometry.Sheaf.Comparison.ANNS.Lefschetz.Frame
public import ANNS.ChapterIII.MetricEvaluation
public import ANNS.ChapterIII.HermitianVolumeRegularity

/-!
# The pointwise inner product of forms

The `L²` inner product of forms of type `(p, q)` is the integral of their pointwise inner product.
At a point it is the sum over the increasing tuples of any real orthonormal basis of the tangent
space. The volume is `ωⁿ / n!` for the fundamental form `ω`, without a further constant.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.HermitianMetric
open ANNS.ChapterIII ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.Frame
open ANNS.ChapterIII.Bidegree.FiberHodge ANNS.ChapterIII.OneOne
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open Bidegree.WithFrame.Connection
open ComplexGeometry.ANNSComparison TopologicalSpace HolBundle HolBundle.Presentation
open FormComparison
open scoped Manifold ContDiff ComplexConjugate ComplexOrder TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (g : HermitianMetric E M) {p q : ℕ}

theorem realInner_toFundamental (x : M) (v w : E) :
    Lefschetz.realInner ((g.toFundamental e).val x) (e v) (e w) = (g.inner x v w : ℂ) := by
  rw [Lefschetz.realInner, ← map_smul e, form_toFundamental, fundamentalForm_apply, g.inner_I]

/-- The pointwise inner product of the vendored theory, in the preferred chart. -/
theorem mixed_point_eq_metricGram (u v : (trivialData E M e).MixedForm ⊤) (x : M) :
    Hodge.point (g.toFundamental e) (constantMetric E M e) u v x =
      metricGram ((g.toFundamental e).val x)
        (evaluate (n := n) (pointDisplay e x).domain (e (chartAt E x x))
          (u.val ⟨pointDisplay e x, le_top⟩ 0))
        (evaluate (n := n) (pointDisplay e x).domain (e (chartAt E x x))
          (v.val ⟨pointDisplay e x, le_top⟩ 0)) := by
  have hx := mem_pointDisplay e (mem_chart_source E x)
  refine (Hodge.point_chart (g.toFundamental e) (constantMetric E M e) _ _
    ⟨pointDisplay e x, le_top⟩ hx).trans ?_
  let a := pointDisplay e x
  let z : a.domain := ⟨a.e x, a.to_domain hx⟩
  have hm : (a.baseMetric (g.toFundamental e)).m z.val = (g.toFundamental e).val x := by
    change baseEntries (g.toFundamental e) ((pure E M e).coord x) _ = _
    rw [baseEntries_eq]
    exact (pure E M e).matrix_self _ x
  have hh : evalM z 1 ((constantMetric E M e).M a) 0 0 = 1 := by
    rw [evalM_apply]
    have hb (y : M) : a.basisVector y 0 = (Pi.single 0 1 : H 1) :=
      (localFrame_read e y _).symm.trans
        (((trivialData E M e).localFrame ()).read_write (Set.mem_univ y) _)
    refine ((constantMetric E M e).gram_apply a z 0 0).trans ?_
    rw [hb]
    change (Pi.single 0 1 : H 1) 0 * conj ((Pi.single 0 1 : H 1) 0) = 1
    simp
  change fiber ((a.baseMetric (g.toFundamental e)).m z.val) (evalM z 1 ((constantMetric E M e).M a))
    _ _ = _
  rw [fiber, Fin.sum_univ_one, Fin.sum_univ_one, hh, one_mul, hm]
  rfl

/-- The same formula for forms of type `(p, q)`. -/
theorem point_eq_metricGram (u v : (trivialData E M e).Form ⊤ p q) (x : M) :
    Hodge.point (g.toFundamental e) (constantMetric E M e)
        ((trivialData E M e).asMixed ⊤ p q u) ((trivialData E M e).asMixed ⊤ p q v) x =
      metricGram ((g.toFundamental e).val x) (Form.point u (pointDisplay e x) x 0)
        (Form.point v (pointDisplay e x) x 0) := by
  have hx := mem_pointDisplay e (mem_chart_source E x)
  rw [mixed_point_eq_metricGram, Form.point_eq u (pointDisplay e x) le_top hx,
    Form.point_eq v (pointDisplay e x) le_top hx]
  rfl

/-- **The pointwise inner product.** For any orthonormal basis `b` of the tangent space at `x`, the
inner product of two forms at `x` is `∑ φ(b_J) conj ψ(b_J)` over the increasing tuples `J`. -/
theorem point_eq_sum (φ ψ : typedForms E M p q) (x : M) (b : Fin (n * 2) → E)
    (hb : ∀ l m, g.inner x (b l) (b m) = if l = m then 1 else 0) :
    Hodge.point (g.toFundamental e) (constantMetric E M e) (mixedCoordinates e p q φ)
        (mixedCoordinates e p q ψ) x =
      ∑ J : Fin (p + q) ↪o Fin (n * 2), φ.val.val x (b ∘ J) * conj (ψ.val.val x (b ∘ J)) := by
  have hx := mem_pointDisplay e (mem_chart_source E x)
  have hm (v : (trivialData E M e).Form ⊤ p q) :=
    mem_exteriorPower_of_type (Form.point_degree v (pointDisplay e x) hx trivial 0)
  have hval (φ : typedForms E M p q) (t : Fin (p + q) → E) :
      φ.val.val x t = realize (n := n) (p + q)
        (Form.point ((formEquiv e p q).symm φ) (pointDisplay e x) x 0) (e ∘ t) := by
    have h := congrFun (congrArg (fun φ : typedForms E M p q ↦ φ.val.val)
      ((formEquiv e p q).apply_symm_apply φ)) x
    exact (DFunLike.congr_fun h t).symm
  refine (g.point_eq_metricGram e _ _ x).trans ?_
  refine (Lefschetz.metricGram_eq_sum_frame ((g.toFundamental e).property.1 x) (e ∘ b)
    (fun l m ↦ ?_) (hm _) (hm _)).trans ?_
  · refine (g.realInner_toFundamental e x (b l) (b m)).trans ?_
    rw [hb]
    split_ifs <;> simp
  · refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [hval φ, hval ψ]
    rfl

include e in
/-- Every tangent space has an orthonormal basis as in `point_eq_sum`. -/
theorem exists_orthonormal (x : M) : ∃ b : Fin (n * 2) → E,
    ∀ l m, g.inner x (b l) (b m) = if l = m then 1 else 0 := by
  obtain ⟨b, hb, -⟩ := Lefschetz.exists_frame ((g.toFundamental e).property.1 x)
  refine ⟨e.symm ∘ b, fun l m ↦ Complex.ofReal_injective ?_⟩
  refine (g.realInner_toFundamental e x _ _).symm.trans ?_
  rw [Function.comp_apply, Function.comp_apply, e.apply_symm_apply, e.apply_symm_apply, hb]
  split_ifs <;> simp

/-- **The `L²` inner product as an integral.** The integrand is the pointwise inner product of
`point_eq_sum`, and the measure is the volume of the metric. -/
theorem l2Inner_eq_integral [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (φ ψ : typedForms E M p q) : g.l2Inner e φ ψ =
      ∫ x, Hodge.point (g.toFundamental e) (constantMetric E M e) (mixedCoordinates e p q φ)
        (mixedCoordinates e p q ψ) x ∂HodgeVolume.dV (g.toFundamental e) := by
  obtain rfl : ‹MeasurableSpace M› = borel M := BorelSpace.measurable_eq
  rfl

/-- **The volume form.** In an admitted chart the density of the volume, times
`dx₁ ∧ dy₁ ∧ ⋯ ∧ dxₙ ∧ dyₙ`, is `ωⁿ / n!`. Here `exteriorIn` is the pullback of the coordinates of
`ω` at each point to the chart. -/
theorem density_eq_fundamentalForm_pow {d : OpenPartialHomeomorph M (H n)}
    (hd : (coordinateAtlas E M e).Admits ⟨n, d⟩) {z : H n} (hz : z ∈ d.target) :
    ((HodgeVolume.factor (g.toFundamental e) d z : ℝ) : ℂ) • orientedVolume n =
      (n.factorial : ℂ)⁻¹ • ((pure E M e).exteriorIn (g.pointForm e) d z) ^ n := by
  have h := (g.toFundamental e).volume_in_frame hd hz
  have hf : (g.toFundamental e).form.val = g.pointForm e := funext (g.ppForm_toFundamental e)
  rw [hf] at h
  rw [← h, riemannianVolume, volume_density ((g.toFundamental e).in_frame hd hz),
    HodgeVolume.factor, baseEntries_eq]

/-- The volume of a set in an admitted chart is the integral of the density of `ωⁿ / n!` for
Lebesgue measure on `ℂⁿ`. -/
theorem volume_image [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {d : OpenPartialHomeomorph M (H n)} (hd : (coordinateAtlas E M e).Admits ⟨n, d⟩)
    {s : Set (H n)} (hs : MeasurableSet s) (h : s ⊆ d.target) :
    HodgeVolume.dV (g.toFundamental e) (d.symm '' s) =
      ∫⁻ z in s, ENNReal.ofReal (HodgeVolume.factor (g.toFundamental e) d z) :=
  HodgeVolume.dV_image (g.toFundamental e) hd hs h

end ComplexGeometry.HermitianMetric
