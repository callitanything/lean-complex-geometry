module

public import ANNS.ChapterIII.CompactDolbeaultHodge
public import ANNS.ChapterIII.TypedNakano
public import ANNS.ChapterIII.LineCurvature
public import ComplexGeometry.LineBundle.Curvature.Closedness
public import ComplexGeometry.LineBundle.Sheaf.LocalFrames
public import ComplexGeometry.Manifold.Hermitian.BundleTransportInternal
public import ComplexGeometry.Manifold.Hermitian.Coordinates
public import ComplexGeometry.Manifold.Hermitian.Decomposition
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Presentation
import ComplexGeometry.Sheaf.Comparison.ANNS.Canonical.SectionModule
import ComplexGeometry.Sheaf.Comparison.ANNS.Lefschetz.Commutator

/-!
# The metric of a weight in the vendored theory of bundles

A weight `u` of a line cocycle gives the metric `exp (2 u) |c|²` in each frame. The vendored theory
writes a metric as `exp (-φ)`, so `φ = -2 u` and `i Θ = i ∂∂̄ φ = -2 i ∂∂̄ u`. This is the curvature
form of the weight, with the same sign and without a factor `1 / (2 π)`.

The bundle is first built from the transition functions. The metric then passes to the bundle that
is recovered from the sheaf of sections, since bundle-valued forms use that bundle.

This module is internal. Import `ComplexGeometry.Manifold.Hermitian.KodairaVanishing` for the
metric and its consequences.
-/

public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.LineCurvature
open ANNS.ChapterIII ANNS.ChapterIII.Bidegree ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree.Frame ANNS.ChapterIII.OneOne ANNS.ChapterIII.Levi TopologicalSpace
open ANNS.ChapterIII.Bidegree.WithFrame Filter
open scoped ContDiff Topology TensorProduct Manifold TauCeti.ComplexManifold

section Local
variable {n : ℕ} {D : Opens (H n)} {z : H n}

private theorem second_ofReal {g : H n → ℝ} (hg : ContDiffAt ℝ 2 g z) (a b : H n) :
    second (fun y ↦ (g y : ℂ)) z a b = (fderiv ℝ (fderiv ℝ g) z a b : ℂ) := by
  have h₁ : fderiv ℝ (fun y ↦ (g y : ℂ)) =ᶠ[𝓝 z] fun y ↦ Complex.ofRealCLM.comp (fderiv ℝ g y) := by
    filter_upwards [hg.eventually (by simp)] with y hy
    exact (Complex.ofRealCLM.hasFDerivAt.comp y (hy.differentiableAt (by simp)).hasFDerivAt).fderiv
  have h₂ : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h₃ := ((ContinuousLinearMap.compL ℝ (H n) ℝ ℂ Complex.ofRealCLM).hasFDerivAt.comp z
    h₂.hasFDerivAt).fderiv
  unfold second
  rw [h₁.fderiv_eq]
  exact congrArg (fun T ↦ T a b) h₃

/-- The form `levi` is linear in the first argument, `leviForm` in the second. -/
private theorem levi_eq_leviForm {g : H n → ℝ} (hg : ContDiffAt ℝ 2 g z) (u v : H n) :
    levi (fun y ↦ (g y : ℂ)) z u v = TauCeti.leviForm g z v u := by
  have hf : ContDiffAt ℝ 2 (fun y ↦ (g y : ℂ)) z := Complex.ofRealCLM.contDiff.contDiffAt.comp z hg
  have hsy (a b : H n) : fderiv ℝ (fderiv ℝ g) z a b = fderiv ℝ (fderiv ℝ g) z b a :=
    (hg.isSymmSndFDerivAt (by simp)).eq a b
  rw [levi_formula hf]
  simp only [second_ofReal hg]
  apply Complex.ext
  · rw [TauCeti.re_leviForm_apply, hsy v u, hsy (Complex.I • v)]
    simp
  · rw [TauCeti.im_leviForm_apply, hsy v, hsy (Complex.I • v)]
    simp

/-- In coordinates `i ∂∂̄ g` is twice the imaginary part of the Levi form. -/
private theorem realize_iddbar (f : Scalar D) {g : H n → ℝ} (hz : z ∈ D)
    (hfg : ∀ y ∈ D, f.val y = g y) (hg : ContDiffAt ℝ 2 g z) (u v : H n) :
    realize 2 (evaluate D z (Complex.I • onForms D .hol (onForms D .anti (f ⊗ₜ[ℂ] 1)))) ![u, v] =
      ((2 * (TauCeti.leviForm g z u v).im : ℝ) : ℂ) := by
  have he : f.val =ᶠ[𝓝 z] fun y ↦ (g y : ℂ) := by
    filter_upwards [D.isOpen.mem_nhds hz] with y hy using hfg y hy
  have hc : ContDiffAt ℝ 2 f.val z :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp z hg).congr_of_eventuallyEq he
  have hg' : ContDiffAt ℝ 2 (fun y ↦ (g y : ℂ)) z := Complex.ofRealCLM.contDiff.contDiffAt.comp z hg
  have hl (a b : H n) : levi f.val z a b = TauCeti.leviForm g z b a := by
    rw [← levi_eq_leviForm hg, levi_formula hc, levi_formula hg']
    unfold second
    rw [he.fderiv.fderiv_eq]
  rw [iddbar_form f hz, realize_pp, realize11_ppForm (fun y ↦ hessian f.val y) z,
    NormalCoordinates.form_value]
  change Complex.I * (h (hessian f.val z) u v - h (hessian f.val z) v u) = _
  rw [← levi_matrix hc, ← levi_matrix hc, hl, hl, ← (TauCeti.isSymm_leviForm hg).eq u v]
  apply Complex.ext <;> simp
  ring

set_option maxRecDepth 4096 in
open scoped ComplexOrder in
/-- For one row whose curvature is the form of the metric matrix, the pointwise operator `[iΘ, Λ]`
is multiplication by `p + q - n`. -/
private theorem fiberA_one {A : Mat n} (hA : A.PosDef) {M : Matrix (Fin 1) (Fin 1) (Alg n)}
    (hM : Complex.I • M 0 0 = ppForm singleRow A) {p q : ℕ} {c : FiberHodge.Coeff n 1}
    (hc : ofType p q (c 0)) :
    ComplexGeometry.HolBundle.Presentation.Hodge.fiberA A M c 0 = ((p : ℂ) + q - n) • c 0 := by
  have h := ComplexGeometry.Lefschetz.commutator hA hc
  have h₁ : ComplexGeometry.HolBundle.Presentation.Hodge.fiberA A M c 0 =
      FiberHodge.wedgeOp A (FiberHodge.lower A (c 0)) -
        FiberHodge.lower A (FiberHodge.wedgeOp A (c 0)) := by
    change Complex.I • ((∑ j, M 0 j * FiberHodge.lower A (c j)) -
      FiberHodge.lower A (∑ j, M 0 j * c j)) = _
    rw [Fin.sum_univ_one, Fin.sum_univ_one, smul_sub, ← map_smul, ← smul_mul_assoc,
      ← smul_mul_assoc, hM]
    rfl
  rw [h₁, ← neg_sub, h, ← neg_smul]
  congr 1
  ring

end Local

section Bundle
open ComplexGeometry.ANNSComparison ComplexGeometry.SurfaceAnalysis.Curvature
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation CategoryTheory Opposite
open BundleTransport

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {ι : Type*} (L : LineCocycle E M ι) {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))

/-- A smooth function on the manifold is smooth in every chart of the coordinate atlas. -/
private theorem contDiffAt_display {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {r : ℕ} [TopologicalSpace (_root_.Bundle.TotalSpace (H r) V)]
    {P : Presentation (coordinateAtlas E M e) V r} (a : P.Display) {w : M → ℝ} {z : H a.dim} (hz : z ∈ a.domain)
    (hw : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ w (a.e.symm z)) : ContDiffAt ℝ ∞ (w ∘ a.e.symm) z := by
  let x := a.e.symm z
  let c : M → H n := fun y ↦ e (chartAt E x y)
  have hc : (coordinateAtlas E M e).Good c x := by
    refine (Atlas.good_iff ((coordinateAtlas E M e).admits_chart x) ((coordinateAtlas E M e).mem x)).mpr ?_
    refine analyticAt_id.congr ?_
    have ht : ((coordinateAtlas E M e).chart x).e x ∈ ((coordinateAtlas E M e).chart x).e.target :=
      ((coordinateAtlas E M e).chart x).e.map_source ((coordinateAtlas E M e).mem x)
    filter_upwards [((coordinateAtlas E M e).chart x).e.open_target.mem_nhds ht] with y hy
    exact (((coordinateAtlas E M e).chart x).e.right_inv hy).symm
  have h₁ : ContDiffAt ℝ ∞ (c ∘ a.e.symm) z := ((a.analytic hz hc).contDiffAt (n := ∞)).restrict_scalars ℝ
  have h₂ : ContDiffAt ℝ ∞ (fun t ↦ w ((chartAt E x).symm (e.symm t))) (c x) := by
    have h' : ContDiffAt ℝ ∞ (w ∘ (chartAt E x).symm) (e.symm (c x)) := by
      have hx : e.symm (c x) = chartAt E x x := e.symm_apply_apply _
      rw [hx]
      exact hw.contDiffAt_comp_chartAt_symm
    exact h'.comp (c x) (e.symm.contDiff.restrict_scalars ℝ).contDiffAt
  refine (ContDiffAt.comp z h₂ h₁).congr_of_eventuallyEq ?_
  have hs : ∀ᶠ y in 𝓝 z, a.e.symm y ∈ (chartAt E x).source :=
    (a.e.continuousAt_symm hz.1).eventually ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))
  filter_upwards [hs] with y hy
  change w (a.e.symm y) = w ((chartAt E x).symm (e.symm (e (chartAt E x (a.e.symm y)))))
  rw [e.symm_apply_apply, (chartAt E x).left_inv hy]

/-! ### Curvature in a frame -/

section Display
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {V : X → Type} [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] {r : ℕ} [TopologicalSpace (_root_.Bundle.TotalSpace (H r) V)]
  {P : Presentation A V r} {T : Opens X}

/-- The display with the preferred chart at a point and a given frame. -/
@[expose] def frameDisplay (f : P.Frame T) (y : X) : P.Display :=
  P.display (A.chart y) (A.admits_chart y) f

theorem mem_frameDisplay (f : P.Frame T) {y : X} (hy : y ∈ T) : y ∈ (frameDisplay f y).base :=
  ⟨A.mem y, hy⟩

end Display

section Frame
variable {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
  {P : Presentation (coordinateAtlas E M e) V 1} {T : Opens M}

/-- **The curvature in the two libraries.** If the square of the norm of a frame is `exp (2 u)`, then
`i Θ` at a point, read in the preferred chart, is `-2 i ∂∂̄ u`. -/
private theorem realize_lineTheta (h : P.Metric) (f : P.Frame T) {y : M} (hy : y ∈ T) {u : M → ℝ}
    (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ u y)
    (hl : ∀ x ∈ T, h.lengthSq (frameDisplay f y) x = Real.exp (2 * u x)) (v w : E) :
    realize 2 (evaluate (n := n) (frameDisplay f y).domain (e (chartAt E y y))
      (Complex.I • h.lineTheta (frameDisplay f y))) ![e v, e w] =
        (((-2 : ℝ) • TauCeti.ddbarForm E u y) ![v, w] : ℂ) := by
  let d := frameDisplay f y
  let k : M → ℝ := (-2 : ℝ) • u
  let g : H n → ℝ := k ∘ d.e.symm
  have hz : e (chartAt E y y) ∈ d.domain := d.to_domain (mem_frameDisplay f hy)
  have hy' : d.e.symm (e (chartAt E y y)) = y := d.e.left_inv (d.source (mem_frameDisplay f hy))
  have hk : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ k y :=
    ((contDiff_const_smul (-2 : ℝ)).contDiffAt.contMDiffAt).comp y hu
  have hk₂ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 k y := hk.of_le (by simp)
  have hg : ContDiffAt ℝ 2 g (e (chartAt E y y)) :=
    (contDiffAt_display e d hz (by rw [hy']; exact hk)).of_le (by simp)
  have hφ (z : H n) (hz : z ∈ d.domain) : (h.φ d).val z = (g z : ℂ) := by
    refine (h.phi_apply d ⟨z, hz⟩).trans (congrArg Complex.ofReal ?_)
    rw [Metric.weight, hl _ (d.from_domain hz).2, Real.log_exp]
    exact (neg_mul _ _).symm
  rw [Metric.lineTheta_partial]
  refine (realize_iddbar (h.φ d) hz hφ hg (e v) (e w)).trans ?_
  refine congrArg Complex.ofReal ?_
  have hc : TauCeti.leviForm g (e (chartAt E y y)) (e v) (e w) = TauCeti.manifoldLeviForm E k y v w := by
    have hs : e.symm (e (chartAt E y y)) = chartAt E y y := e.symm_apply_apply _
    have h := TauCeti.leviForm_comp_apply (f := k ∘ (chartAt E y).symm) (g := e.symm)
      (b := e (chartAt E y y)) (by rw [hs]; exact hk₂.contDiffAt_comp_chartAt_symm)
      e.symm.contDiff.contDiffAt (e v) (e w)
    rw [e.symm.fderiv, hs] at h
    refine h.trans ?_
    change TauCeti.leviForm _ _ (e.symm (e v)) (e.symm (e w)) = _
    rw [e.symm_apply_apply, e.symm_apply_apply, TauCeti.manifoldLeviForm_def]
  refine (congrArg (fun t : ℂ ↦ 2 * t.im) hc).trans ?_
  rw [← TauCeti.ddbarForm_apply_of_contMDiffAt hk₂]
  exact congrFun (congrArg DFunLike.coe (congrFun (TauCeti.ddbarForm_smul (-2 : ℝ) u) y)) _

end Frame

/-- If the values of `i Θ` are those of the fundamental form, then `i Θ` is the form of the metric
matrix. -/
private theorem lineTheta_eq_ppForm {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
    {P : Presentation (coordinateAtlas E M (modelCoordinates E)) V 1} {T : Opens M} (h : P.Metric)
    (f : P.Frame T) {y : M} (hy : y ∈ T) (g : HermitianMetric E M)
    (hg : ∀ v w : E, realize 2 (evaluate (n := Module.finrank ℂ E)
      (frameDisplay f y).domain (modelCoordinates E (chartAt E y y))
        (Complex.I • h.lineTheta (frameDisplay f y)))
          ![modelCoordinates E v, modelCoordinates E w] = (g.fundamentalForm.val y ![v, w] : ℂ)) :
    evaluate (n := Module.finrank ℂ E) (frameDisplay f y).domain
      (modelCoordinates E (chartAt E y y))
        (Complex.I • h.lineTheta (frameDisplay f y)) =
      ppForm singleRow (g.toFundamental.val y) := by
  let e := modelCoordinates E
  have hz : e (chartAt E y y) ∈ (frameDisplay f y).domain :=
    (frameDisplay f y).to_domain (mem_frameDisplay f hy)
  refine FormComparison.realize_injective_of_type
    (evaluate_type (Submodule.smul_mem _ _ (h.lineTheta_type _)) hz)
    (by rw [g.ppForm_toFundamental]; exact g.type_pointForm y)
    (ContinuousAlternatingMap.ext fun t ↦ ?_)
  have ht : t = ![e (e.symm (t 0)), e (e.symm (t 1))] := by
    funext i
    fin_cases i <;> simp
  rw [ht]
  exact (hg _ _).trans (g.form_toFundamental y _ _).symm

set_option maxRecDepth 4096 in
open scoped ComplexOrder in
open Hodge in
/-- **The curvature operator.** Suppose that near each point there is a frame in which `i Θ` is the
fundamental form. Then `[iΘ, Λ]` is multiplication by `p + q - n` on forms of type `(p, q)`. -/
theorem curvatureA_eq_smul {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
    {P : Presentation (coordinateAtlas E M (modelCoordinates E)) V 1} (h : P.Metric)
    (g : HermitianMetric E M)
    (H : ∀ y : M, ∃ (T : Opens M) (f : P.Frame T), y ∈ T ∧ ∀ v w : E,
      realize 2 (evaluate (n := Module.finrank ℂ E) (frameDisplay f y).domain
        (modelCoordinates E (chartAt E y y))
          (Complex.I • h.lineTheta (frameDisplay f y)))
            ![modelCoordinates E v, modelCoordinates E w] = (g.fundamentalForm.val y ![v, w] : ℂ))
    {p q : ℕ} (v : P.Form ⊤ p q) :
    curvatureA g.toFundamental h ⊤ p q v = ((p : ℂ) + q - Module.finrank ℂ E) • v := by
  refine Form.point_ext fun a y ha _ i ↦ ?_
  obtain ⟨T, f, hy, hf⟩ := H y
  let e := modelCoordinates E
  let d := frameDisplay f y
  let b : P.Inside ⊤ := ⟨d, le_top⟩
  have hd : y ∈ d.base := mem_frameDisplay f hy
  let z : d.domain := ⟨d.e y, d.to_domain hd⟩
  let A : Mat (Module.finrank ℂ E) := g.toFundamental.val y
  have hm : (d.baseMetric g.toFundamental).m z.val = A := by
    refine (congrFun (baseEntries_eq (b := ANNSComparison.pure E M e) g.toFundamental _) _).trans ?_
    exact (ANNSComparison.pure E M e).matrix_self g.toFundamental.val y
  have hw : ofType p q (Form.point v d y 0) := Form.point_degree v d hd trivial 0
  have hpos : A.PosDef := hm ▸ (d.baseMetric g.toFundamental).pos _ z.property
  have hv : values (P.asMixed ⊤ p q v) b z 0 = Form.point v d y 0 :=
    (Form.point_eq v d le_top hd 0).symm
  have key : Form.point (curvatureA g.toFundamental h ⊤ p q v) d y 0 =
      ((p : ℂ) + q - Module.finrank ℂ E) • Form.point v d y 0 := by
    refine (Form.point_eq _ d le_top hd 0).trans
      ((congrFun (curvatureA_value g.toFundamental h v b z) 0).trans ?_)
    rw [hm]
    refine (fiberA_one hpos (M := thetaValue h b z) ?_ (p := p) (q := q)
      (c := values (P.asMixed ⊤ p q v) b z) (hv ▸ hw)).trans (by rw [hv])
    exact ((evaluate (n := Module.finrank ℂ E) d.domain z.val).map_smul _ _).symm.trans
      (lineTheta_eq_ppForm h f hy g hf)
  rw [Form.point_change _ a d ha hd trivial, Form.point_smul, Form.point_change v a d ha hd trivial,
    Fin.sum_univ_one, Fin.sum_univ_one]
  refine (congrArg (fun t ↦ a.coefficient d i 0 y • Bidegree.back (Jacobian.hol (a.coords d) (a.e y)) t)
    key).trans ?_
  rw [map_smul, smul_comm]

set_option maxHeartbeats 1000000 in
open Hodge in
/-- **Vanishing of harmonic forms.** On a compact Kähler manifold a harmonic form is zero if the
curvature operator multiplies it by a positive number. -/
theorem harmonic_eq_zero [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] {r : ℕ}
    [TopologicalSpace (_root_.Bundle.TotalSpace (H r) V)]
    {P : Presentation (coordinateAtlas E M (modelCoordinates E)) V r} (h : P.Metric)
    (g : HermitianMetric E M) (hk : g.IsKahler) {p q : ℕ} {c : ℝ} (hp : 0 < c) {v : P.Form ⊤ p q}
    (hc : curvatureA g.toFundamental h ⊤ p q v = (c : ℂ) • v)
    (hv : v ∈ harmonic g.toFundamental h p q) : v = 0 := by
  let G := g.toFundamental
  let u := P.asMixed ⊤ p q v
  have hu : Compact u := ⟨Set.univ, isCompact_univ, fun _ _ e ↦ (e trivial).elim⟩
  have h₀ : box G h ⊤ u = 0 := by
    have hz : laplace G h ⊤ p q v = 0 := hv
    have h := congrArg (P.asMixed ⊤ p q) hz
    rw [map_zero] at h
    exact h
  have hc' : nakano G h ⊤ u = (c : ℂ) • u :=
    (congrArg (P.asMixed ⊤ p q) hc).trans (map_smul _ _ _)
  have he := energy_identity G h (g.isKahler_iff.mp hk) hu
  have hb := box_energy G h hu
  have hs (c : ℂ) : l2 G h (c • u) u = c * l2 G h u u := by
    simp only [l2, point_smul, MeasureTheory.integral_const_mul]
  have hz : l2 G h (box G h ⊤ u) u = 0 := by
    have h := hs 0
    rwa [zero_smul, zero_mul, ← h₀] at h
  have hn : l2 G h (nakano G h ⊤ u) u = ((c * l2Norm G h u ^ 2 : ℝ) : ℂ) := by
    rw [hc', hs, l2_self, ← Complex.ofReal_mul]
  have he' := (hb.symm.trans hz).symm.trans (he.trans (congrArg (_ + ·) hn))
  rw [← Complex.ofReal_add] at he'
  have hr := Complex.ofReal_eq_zero.mp he'.symm
  have h₂ : l2Norm G h u ^ 2 = 0 := by
    have h₃ := sq_nonneg (l2Norm G h (hol h ⊤ u))
    have h₄ := sq_nonneg (l2Norm G h (holDag G P ⊤ u))
    have h₅ := sq_nonneg (l2Norm G h u)
    exact le_antisymm (by nlinarith) h₅
  have h₆ : u = 0 := l2_definite G h hu (by rw [l2_self, h₂, Complex.ofReal_zero])
  exact P.asMixed_injective ⊤ p q (h₆.trans (map_zero _).symm)

/-! ### The bundle of a cocycle -/

/-- The frames of the line bundle as coordinates. The index is a point with its preferred frame,
so that the index type of the cocycle may lie in any universe. -/
private def lineCoordinates : Coordinates (coordinateAtlas E M e) (fun _ : M ↦ ℂ) 1 where
  I := M
  U p := L.domain (L.indexAt p)
  cover x := ⟨x, L.mem_domain x⟩
  read p x := LinearMap.pi fun _ ↦ L.factor (L.indexAt x) (L.indexAt p) x • LinearMap.id
  write p x := L.factor (L.indexAt p) (L.indexAt x) x • LinearMap.proj 0
  left p x hx v := by
    have h := L.comp (L.indexAt x) (L.indexAt p) (L.indexAt x) x (L.mem_domain x) hx (L.mem_domain x)
    rw [L.self _ x (L.mem_domain x)] at h
    simp [← mul_assoc, ← h]
  right p x hx v := by
    have h := L.comp (L.indexAt p) (L.indexAt x) (L.indexAt p) x hx (L.mem_domain x) hx
    rw [L.self _ x hx] at h
    funext i
    rw [Subsingleton.elim i 0]
    simp [← mul_assoc, ← h]
  good p q x hp hq v := by
    refine Atlas.good_pi.mpr fun i ↦ (good_iff E M e _ x).mpr ?_
    have hr : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (L.factor (L.indexAt p) (L.indexAt q)) x :=
      (L.regular _ _ x ⟨hp, hq⟩).contMDiffAt
        (((L.domain _).isOpen.inter (L.domain _).isOpen).mem_nhds ⟨hp, hq⟩)
    refine (hr.mul (contMDiffAt_const (c := v 0))).congr_of_eventuallyEq ?_
    filter_upwards [(L.domain _).isOpen.mem_nhds hp, (L.domain _).isOpen.mem_nhds hq] with y hy hz
    change L.factor _ _ y * (L.factor _ _ y * v 0) = L.factor _ _ y * v 0
    rw [L.comp _ (L.indexAt y) _ y hy (L.mem_domain y) hz, mul_assoc]

/-- The line bundle of a cocycle in the vendored theory. -/
private def lineObject : Object (coordinateAtlas E M e) 1 := (lineCoordinates L e).object

variable {L} (a : Weight L)

/-- The Hermitian form `t c d̄` on the complex line. -/
private def scalarPairing (t : ℝ) : ℂ →ₗ[ℂ] ℂ →ₗ⋆[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun c d ↦ (t : ℂ) * (c * (starRingEnd ℂ) d))
    (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring)
    (fun _ _ _ ↦ by rw [map_add]; ring)
    (fun _ _ _ ↦ by rw [smul_eq_mul, map_mul, smul_eq_mul]; ring)

private theorem scalarPairing_apply (t : ℝ) (c d : ℂ) :
    scalarPairing t c d = (t : ℂ) * (c * (starRingEnd ℂ) d) := rfl

private theorem scalarPairing_symm (t : ℝ) (c d : ℂ) :
    scalarPairing t c d = (starRingEnd ℂ) (scalarPairing t d c) := by
  rw [scalarPairing_apply, scalarPairing_apply]
  simp [mul_comm]

open scoped ComplexOrder in
private theorem scalarPairing_pos {t : ℝ} (ht : 0 < t) {c : ℂ} (hc : c ≠ 0) : 0 < scalarPairing t c c := by
  rw [scalarPairing_apply, Complex.mul_conj]
  exact_mod_cast mul_pos ht (Complex.normSq_pos.mpr hc)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- In the frame of any index the weight `u` gives the square `exp (2 u) |c|²` of the norm. -/
private theorem scalarPairing_frame {i : ι} {x : M} (hi : x ∈ L.domain i) (c d : ℂ) :
    scalarPairing (Real.exp (2 * a.u (L.indexAt x) x)) c d = (Real.exp (2 * a.u i x) : ℂ) *
      ((L.factor (L.indexAt x) i x * c) * (starRingEnd ℂ) (L.factor (L.indexAt x) i x * d)) := by
  have hn := norm_pos_iff.mpr (L.factor_ne_zero (L.mem_domain x) hi)
  have hg := a.glue (L.indexAt x) i x (L.mem_domain x) hi
  have he : Real.exp (2 * a.u (L.indexAt x) x) =
      Real.exp (2 * a.u i x) * ‖L.factor (L.indexAt x) i x‖ ^ 2 := by
    rw [hg, mul_add, Real.exp_add, two_mul (Real.log _), Real.exp_add, Real.exp_log hn, sq]
  rw [scalarPairing_apply, he, map_mul, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
  ring

/-- The metric with weights `u`: in the frame of `i` the square of the norm of `c` is
`exp (2 u_i) |c|²`. -/
private def lineMetric : (lineObject L e).data.Metric where
  form x := scalarPairing (Real.exp (2 * a.u (L.indexAt x) x))
  symm _ u v := scalarPairing_symm _ u v
  pos x u hu := scalarPairing_pos (Real.exp_pos _) hu
  smooth d i j z hz := by
    refine ContDiffAt.contDiffWithinAt ?_
    let x := d.e.symm z
    have hx : x ∈ d.base := d.from_domain hz
    have hp : x ∈ L.domain (L.indexAt x) := L.mem_domain x
    -- the coefficients of the frame of the display in the frame at `x`
    let c (k : Fin 1) (y : M) : ℂ := L.factor (L.indexAt y) (L.indexAt x) y * (show ℂ from d.basisVector y k)
    have hc (k : Fin 1) : ContDiffAt ℝ ∞ (c k ∘ d.e.symm) z := by
      have h := ((lineCoordinates L e).good_iff (i := x) hp).mp
        (d.frame.column_good (d.valid hx) k)
      exact ((d.analytic hz (Atlas.good_pi.mp h 0)).contDiffAt (n := ∞)).restrict_scalars ℝ
    have hu := contDiffAt_display e d hz (a.smooth _ x hp)
    have he : ContDiffAt ℝ ∞ (fun y ↦ ((Real.exp (2 * (a.u (L.indexAt x) ∘ d.e.symm) y) : ℝ) : ℂ) *
        ((c i ∘ d.e.symm) y * (starRingEnd ℂ) ((c j ∘ d.e.symm) y))) z :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_const.mul hu).exp).mul
        ((hc i).mul (Complex.conjCLE.contDiff.contDiffAt.comp z (hc j)))
    refine he.congr_of_eventuallyEq ?_
    have hs : ∀ᶠ y in 𝓝 z, d.e.symm y ∈ L.domain (L.indexAt x) :=
      (d.e.continuousAt_symm hz.1).eventually ((L.domain _).isOpen.mem_nhds hp)
    filter_upwards [hs] with y hy
    exact scalarPairing_frame a hy _ _

variable (L) in
/-- The square of the norm of the preferred frame at a point is `exp (2 u)`. -/
private theorem lineMetric_lengthSq {y : M} (x : M) (hp : x ∈ L.domain (L.indexAt y)) :
    (lineMetric (modelCoordinates E) a).lengthSq (frameDisplay ((lineObject L (modelCoordinates E)).data.localFrame y) y) x =
      Real.exp (2 * a.u (L.indexAt y) x) := by
  let b : ℂ := (frameDisplay ((lineObject L (modelCoordinates E)).data.localFrame y) y).basisVector x 0
  have hb : L.factor (L.indexAt x) (L.indexAt y) x * b = 1 := by
    have h := (lineObject L (modelCoordinates E)).data.read_write (i := y) hp (Pi.single 0 1)
    have h₁ : b = (lineObject L (modelCoordinates E)).data.write y x (Pi.single 0 1) :=
      ((lineObject L (modelCoordinates E)).data.localFrame y).column hp 0 |>.trans (by
        change ((Pi.basisFun ℂ (Fin 1)).map
          ((lineObject L (modelCoordinates E)).data.frameEquiv y x hp).symm) 0 = _
        rw [Module.Basis.map_apply, Pi.basisFun_apply]
        rfl)
    have h₂ := congrFun (((lineCoordinates L (modelCoordinates E)).read_eq (i := y) hp b).symm.trans
      ((congrArg ((lineObject L (modelCoordinates E)).data.read y x) h₁).trans h)) 0
    exact h₂.trans (by simp)
  have h := scalarPairing_frame a hp b b
  change (scalarPairing (Real.exp (2 * a.u (L.indexAt x) x)) b b).re = _
  rw [h, hb, map_one, mul_one, mul_one, Complex.ofReal_re]

/-- The same line bundle indexed by points with their preferred frames. -/
private def pointCocycle (L : LineCocycle E M ι) : LineCocycle E M M where
  domain p := L.domain (L.indexAt p)
  indexAt := id
  mem_domain := L.mem_domain
  factor p q := L.factor (L.indexAt p) (L.indexAt q)
  regular _ _ := L.regular _ _
  self _ _ h := L.self _ _ h
  comp _ _ _ _ hi hj hk := L.comp _ _ _ _ hi hj hk

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Changing the index does not change the holomorphic sections. -/
private theorem pointCocycle_sectionsOn (U : Opens M) : (pointCocycle L).sectionsOn U = L.sectionsOn U :=
  Submodule.ext fun s ↦ by
    rw [LineCocycle.sectionsOn, LineCocycle.sectionsOn, LineCocycle.mem_sections_iff_at_index,
      LineCocycle.mem_sections_iff_at_index]
    rfl

variable (L) in
/-- The identity on sections over an open set. -/
private def pointSections (U : Opens M) : (pointCocycle L).moduleSheaf.val.obj (op U)
    ≃ₗ[(holomorphicStructureSheaf E M).obj.obj (op U)] L.moduleSheaf.val.obj (op U) where
  toFun := fun s : (pointCocycle L).sectionsOn U ↦
    (⟨s.val, (pointCocycle_sectionsOn (L := L) U).le s.property⟩ : L.sectionsOn U)
  invFun := fun s : L.sectionsOn U ↦
    (⟨s.val, (pointCocycle_sectionsOn (L := L) U).ge s.property⟩ : (pointCocycle L).sectionsOn U)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (L) in
/-- Changing the index does not change the sheaf of sections. -/
private def pointCocycleIso : (pointCocycle L).moduleSheaf ≅ L.moduleSheaf :=
  (SheafOfModules.forget _).preimageIso (PresheafOfModules.isoMk
    (fun U ↦ (pointSections L U.unop).toModuleIso) (by intro A B f; ext; rfl))

variable (L) in
private def lineMatch : PresentationMatch (pointCocycle L) (lineObject L e).data where
  slot := 0
  uniq i := Subsingleton.elim i 0
  index p := p
  source _ _ h := h
  factor i j x hi hj v := by
    have h₁ := congrFun ((lineCoordinates L e).read_eq (i := j) hj v) 0
    have h₂ := congrFun ((lineCoordinates L e).read_eq (i := i) hi v) 0
    refine h₁.trans (Eq.trans ?_ (congrArg (L.factor (L.indexAt i) (L.indexAt j) x * ·) h₂).symm)
    change L.factor _ _ x * (show ℂ from v) = L.factor _ _ x * (L.factor _ _ x * (show ℂ from v))
    rw [L.comp _ (L.indexAt i) _ x (L.mem_domain x) hi hj, mul_assoc]

variable (L) in
/-- The isomorphism of the bundle recovered from the module sheaf with the bundle of the cocycle. -/
private def recoveredIso : (framedBundle E M e L.moduleSheaf L.hasLocalFrames).data.Iso (lineObject L e).data :=
  isoEquiv _ _ ((framedBundleIso E M e L.moduleSheaf L.hasLocalFrames).symm ≪≫
    (SheafOfModules.restrictScalars (structureIso E M e).hom).mapIso (pointCocycleIso L).symm ≪≫
      (lineMatch L e).matchIso.symm)

/-! ### The metric on the bundle recovered from the sheaf of sections -/

/-- The pulled back metric has the same values on the frame that corresponds to a given frame. -/
private theorem pullMetric_form_reverse {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
    {V W : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (_root_.Bundle.TotalSpace (H r) V)] [∀ x, AddCommGroup (W x)]
    [∀ x, Module ℂ (W x)] [TopologicalSpace (_root_.Bundle.TotalSpace (H r) W)]
    {P : Presentation A V r} {Q : Presentation A W r} (d : P.Iso Q) (h : Q.Metric) {T : Opens X} (f : Q.Frame T) (x : X)
    (i j : Fin r) :
    (pullMetric d h).form x ((Q.sendFrame P (reverse d) f rfl).write x (Pi.single i 1))
      ((Q.sendFrame P (reverse d) f rfl).write x (Pi.single j 1)) =
        h.form x (f.write x (Pi.single i 1)) (f.write x (Pi.single j 1)) := by
  have hf (i : Fin r) : d.val x ((Q.sendFrame P (reverse d) f rfl).write x (Pi.single i 1)) =
      f.write x (Pi.single i 1) := by
    rw [sendFrame_write]
    exact (d.val x).apply_symm_apply _
  exact congrArg₂ (fun u v ↦ h.form x u v) (hf i) (hf j)

/-- The metric of a weight on the bundle used for bundle-valued forms. -/
def recoveredMetric : (framedBundle E M (modelCoordinates E) L.moduleSheaf L.hasLocalFrames).data.Metric :=
  pullMetric (recoveredIso L (modelCoordinates E)) (lineMetric (modelCoordinates E) a)

variable (L) in
/-- The image of the preferred frame at a point. -/
def recoveredFrame (y : M) : (framedBundle E M (modelCoordinates E) L.moduleSheaf
    L.hasLocalFrames).data.Frame (L.domain (L.indexAt y)) :=
  sendFrame _ _ (reverse (recoveredIso L (modelCoordinates E)))
    ((lineObject L (modelCoordinates E)).data.localFrame y) rfl

/-- The square of the norm of the preferred frame is `exp (2 u)`. -/
theorem recoveredMetric_lengthSq {y x : M} (hx : x ∈ L.domain (L.indexAt y)) :
    (recoveredMetric a).lengthSq (frameDisplay (recoveredFrame L y) y) x =
      Real.exp (2 * a.u (L.indexAt y) x) := by
  refine Eq.trans ?_ (lineMetric_lengthSq L a x hx)
  exact congrArg Complex.re (pullMetric_form_reverse _ _
    ((lineObject L (modelCoordinates E)).data.localFrame y) x 0 0)

/-- The value of the metric on the preferred frame at a point. -/
theorem recoveredMetric_form (y : M) :
    (recoveredMetric a).form y ((recoveredFrame L y).write y (Pi.single 0 1))
      ((recoveredFrame L y).write y (Pi.single 0 1)) = (Real.exp (2 * a.u (L.indexAt y) y) : ℂ) :=
  ((recoveredMetric a).lengthSq_coe (frameDisplay (recoveredFrame L y) y) y).symm.trans
    (congrArg Complex.ofReal (recoveredMetric_lengthSq a (L.mem_domain y)))

/-- **The curvature of the metric of a weight.** At each point `i Θ`, read in the preferred chart and
frame, is the curvature form of the weight. -/
theorem realize_recoveredMetric [T2Space M] (y : M) (v w : E) :
    realize 2 (evaluate (n := Module.finrank ℂ E)
      (frameDisplay (recoveredFrame L y) y).domain
        (modelCoordinates E (chartAt E y y))
          (Complex.I • (recoveredMetric a).lineTheta
            (frameDisplay (recoveredFrame L y) y)))
              ![modelCoordinates E v, modelCoordinates E w] = (a.form.val y ![v, w] : ℂ) := by
  rw [a.form_apply (L.mem_domain y)]
  exact realize_lineTheta _ _ (recoveredFrame L y) (L.mem_domain y) (a.smooth _ y (L.mem_domain y))
    (fun _ hx ↦ recoveredMetric_lengthSq a hx) v w

/-! ### The trivial line bundle -/

section Trivial
variable (E M)
open FormComparison HermitianMetric

private def transIso {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ} {U V W : X → Type}
    [∀ x, AddCommGroup (U x)] [∀ x, Module ℂ (U x)] [TopologicalSpace (_root_.Bundle.TotalSpace (H r) U)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [TopologicalSpace (_root_.Bundle.TotalSpace (H r) V)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)] [TopologicalSpace (_root_.Bundle.TotalSpace (H r) W)]
    {P : Presentation A U r} {Q : Presentation A V r} {R : Presentation A W r} (d : P.Iso Q)
    (e : Q.Iso R) : P.Iso R :=
  ⟨fun x ↦ (d.val x).trans (e.val x), fun z ↦ (e.property _).comp (d.property z)⟩

private def trivialFiber : (lineObject (LineCocycle.trivial E M) (modelCoordinates E)).data.Iso
    (trivialData E M (modelCoordinates E)) :=
  ⟨fun _ ↦ (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm, by
    refine of_operators _ _ fun x ↦ ⟨x, (), Opens.mem_top x, Set.mem_univ x, ?_⟩
    have h : (fun _ : M ↦ ContinuousLinearMap.id ℂ (H 1)) = (lineObject (LineCocycle.trivial E M)
        (modelCoordinates E)).data.operator (trivialData E M (modelCoordinates E))
          (b := fun _ ↦ ((LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm : ℂ ≃ₗ[ℂ] H 1).toLinearMap) x () := by
      funext y
      refine ContinuousLinearMap.ext fun w ↦ ?_
      have hw : (lineObject (LineCocycle.trivial E M) (modelCoordinates E)).data.write x y w = w 0 :=
        ((lineCoordinates (LineCocycle.trivial E M) (modelCoordinates E)).write_eq (i := x)
          (Opens.mem_top y) w).trans (one_mul (w 0))
      refine Eq.symm ((operator_apply _ _ _ _ _).trans ?_)
      rw [hw]
      refine (LinearMap.congr_fun (ProductBundle.read (coordinateAtlas E M (modelCoordinates E)) 1 () y)
        _).trans ?_
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    rw [← h]
    exact Atlas.good_const _⟩

/-- The bundle recovered from the sheaf of functions is the product bundle. -/
def trivialIso : (framedBundle E M (modelCoordinates E) (LineCocycle.trivial E M).moduleSheaf
    (LineCocycle.trivial E M).hasLocalFrames).data.Iso (trivialData E M (modelCoordinates E)) :=
  transIso (recoveredIso (LineCocycle.trivial E M) (modelCoordinates E)) (trivialFiber E M)

variable {E M}

/-- The metric of the zero weight is the constant metric. -/
theorem recoveredMetric_trivial (a : Weight (LineCocycle.trivial E M)) (ha : ∀ i x, a.u i x = 0) :
    recoveredMetric a = pullMetric (trivialIso E M) (constantMetric E M) := by
  have h : (recoveredMetric a).form = (pullMetric (trivialIso E M) (constantMetric E M)).form := by
    funext x
    refine LinearMap.ext₂ fun u v ↦ ?_
    change scalarPairing (Real.exp (2 * a.u _ x)) _ _ = _
    rw [ha, mul_zero, Real.exp_zero, scalarPairing_apply, Complex.ofReal_one, one_mul]
    rfl
  cases hk : recoveredMetric a
  cases hl : pullMetric (trivialIso E M) (constantMetric E M)
  rw [hk, hl] at h
  cases h
  rfl

/-- The preferred frame corresponds to the constant frame. -/
theorem trivialIso_recoveredFrame (y x : M) :
    (trivialIso E M).val x ((recoveredFrame (LineCocycle.trivial E M) y).write x (Pi.single 0 1)) =
      (Pi.single 0 1 : Fin 1 → ℂ) := by
  let L := LineCocycle.trivial E M
  let P := (lineObject L (modelCoordinates E)).data
  let R := recoveredIso L (modelCoordinates E)
  have h₁ : R.val x ((recoveredFrame L y).write x (Pi.single 0 1)) =
      (P.localFrame y).write x (Pi.single 0 1) :=
    (congrArg (R.val x) (sendFrame_write (reverse R) (P.localFrame y) x _)).trans
      ((R.val x).apply_symm_apply _)
  have hx : x ∈ P.U y := Opens.mem_top x
  have h₂ : (P.localFrame y).write x (Pi.single 0 1) = P.write y x (Pi.single 0 1) :=
    ((P.localFrame y).column hx 0).trans (by
      change ((Pi.basisFun ℂ (Fin 1)).map (P.frameEquiv y x hx).symm) 0 = _
      rw [Module.Basis.map_apply, Pi.basisFun_apply]
      rfl)
  have h₃ : P.write y x (Pi.single 0 1) = (1 : ℂ) :=
    ((lineCoordinates L (modelCoordinates E)).write_eq (i := y) hx _).trans (by
      change (1 : ℂ) * (Pi.single 0 1 : H 1) 0 = 1
      simp)
  refine (congrArg ((trivialFiber E M).val x) (h₁.trans (h₂.trans h₃))).trans ?_
  funext i
  rw [Subsingleton.elim i 0]
  exact Pi.single_eq_same (M := fun _ : Fin 1 ↦ ℂ) 0 1 |>.symm

end Trivial

end Bundle
end ComplexGeometry.LineCurvature
