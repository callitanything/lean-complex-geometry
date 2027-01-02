module

public import ComplexGeometry.Manifold.Hermitian.Adjoint
public import ComplexGeometry.Manifold.Hermitian.KodairaVanishing
import all ComplexGeometry.Manifold.Hermitian.KodairaVanishing
import ComplexGeometry.Manifold.Hermitian.LineMetricInternal
import all ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.BaseForm
import ComplexGeometry.Manifold.Hermitian.Operators
import ComplexGeometry.Manifold.Hermitian.Pointwise

/-!
# The curvature operator of a line bundle

Let `L` be a holomorphic line bundle with the metric of a weight, `θ` its curvature form, and `Λ` the
adjoint of the product with the fundamental form of a Hermitian metric. The curvature operator on
forms with values in `L` is `v ↦ θ ∧ Λv - Λ(θ ∧ v)`.

A form with values in `L` is read as a complex-valued form in the preferred frame at each point, as
for the sections of `L`. This reading describes the product, the operator `Λ` and the metric of a
weight by the scalar operations. For the trivial line bundle with weight zero the inner products, the
`∂̄`-Laplacian on a compact manifold and the harmonic forms are the scalar ones.
-/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ComplexGeometry ComplexGeometry.ANNSComparison TopologicalSpace HolomorphicModule FormComparison
open ComplexGeometry.SurfaceAnalysis.Curvature BundleTransport LineCurvature
open ANNS.ChapterIII ANNS.ChapterIII.Bidegree
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open scoped Manifold ContDiff ComplexConjugate TauCeti.ComplexManifold

namespace ComplexGeometry

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {p q : ℕ}

local notation "𝐞" => modelCoordinates E
local notation "𝐧" => Module.finrank ℂ E

/-! ### Values at a point

In the preferred chart at a point and a given frame, the operators act on the components of a form as
elements of the exterior algebra. -/

section Lower
open ANNS.ChapterIII.ComplexTangent
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n : ℕ} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H r) V)] {P : Presentation A V r}
  {b : A.Pure n} (g : Fundamental.Metric b)

/-- The adjoint of the product with the fundamental form, on forms of type `(p + 1, q + 1)`. -/
private def typedLower (p q : ℕ) : P.Form ⊤ (p + 1) (q + 1) →ₗ[ℂ] P.Form ⊤ p q where
  toFun v := ⟨(Hodge.lowerE g P ⊤ (P.asMixed ⊤ (p + 1) (q + 1) v)).val,
    (Hodge.lowerE g P ⊤ (P.asMixed ⊤ (p + 1) (q + 1) v)).property,
    Hodge.lower_type (p := p + 1) (q := q + 1) g v.property.2⟩
  map_add' v w := Subtype.ext (congrArg (fun u : P.MixedForm ⊤ ↦ u.val)
    ((congrArg (Hodge.lowerE g P ⊤) (map_add (P.asMixed ⊤ (p + 1) (q + 1)) v w)).trans (map_add _ _ _)))
  map_smul' c v := Subtype.ext (congrArg (fun u : P.MixedForm ⊤ ↦ u.val)
    ((congrArg (Hodge.lowerE g P ⊤) (map_smul (P.asMixed ⊤ (p + 1) (q + 1)) c v)).trans (map_smul _ _ _)))

end Lower

section Point
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.Bidegree.WithFrame
open ANNS.ChapterIII.Bidegree.WithFrame.Connection
variable {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] {r : ℕ}
  [TopologicalSpace (_root_.Bundle.TotalSpace (H r) V)]
  {P : Presentation (coordinateAtlas E M (modelCoordinates E)) V r} {T : Opens M} {k l : ℕ}

/-- The element of the exterior algebra given by a scalar form at a point. -/
private def scalarPoint (θ : typedForms E M k l) (y : M) : Alg 𝐧 :=
  Form.point ((formEquiv 𝐞 k l).symm θ) (pointDisplay 𝐞 y) y 0

private theorem scalarPoint_type (θ : typedForms E M k l) (y : M) : ofType k l (scalarPoint θ y) :=
  Form.point_degree _ (pointDisplay 𝐞 y) (mem_pointDisplay 𝐞 (mem_chart_source E y)) trivial 0

private theorem realize_scalarPoint (θ : typedForms E M k l) (y : M) (t : Fin (k + l) → E) :
    Frame.realize (n := 𝐧) (k + l) (scalarPoint θ y) (𝐞 ∘ t) = θ.val.val y t := by
  have h := congrFun (congrArg (fun φ : typedForms E M k l ↦ φ.val.val)
    ((formEquiv 𝐞 k l).apply_symm_apply θ)) y
  exact DFunLike.congr_fun h t

variable (P) in
/-- A scalar form read in the displays of a bundle. -/
private def scalarBase (θ : typedForms E M k l) : P.BaseForm ⊤ where
  val a := ((formEquiv 𝐞 k l).symm θ).val ⟨ScalarForm.display a.val, le_top⟩ 0
  change a b _ _ h := by
    let w := (formEquiv 𝐞 k l).symm θ
    have h₁ := w.property.1 (ScalarForm.display a) (ScalarForm.display b) le_top le_top h
    have h₂ : w.val ⟨ScalarForm.display b, le_top⟩ =
        fun _ ↦ w.val ⟨ScalarForm.display b, le_top⟩ 0 :=
      funext fun i ↦ congrArg _ (Subsingleton.elim i 0)
    exact congrFun (h₁.trans ((congrArg _ h₂).trans (ScalarForm.transform_display a b h _))) 0

private theorem evaluate_scalarBase (θ : typedForms E M k l) (f : P.Frame T) {y : M} (hy : y ∈ T) :
    evaluate (n := 𝐧) (frameDisplay f y).domain (𝐞 (chartAt E y y))
      ((scalarBase P θ).val ⟨frameDisplay f y, le_top⟩) = scalarPoint θ y := by
  let w := (formEquiv 𝐞 k l).symm θ
  let d : (trivialData E M 𝐞).Display := ScalarForm.display (frameDisplay f y)
  let c : (trivialData E M 𝐞).Display := pointDisplay 𝐞 y
  have hd : y ∈ d.base := ⟨(coordinateAtlas E M 𝐞).mem y, hy⟩
  have hc : y ∈ c.base := mem_pointDisplay 𝐞 (mem_chart_source E y)
  have h : d.cut c.base = c.cut d.base := by
    have hb : d.base ⊓ c.base = c.base ⊓ d.base := inf_comm _ _
    change Display.mk _ _ _ _ (d.base ⊓ c.base) _ _ = Display.mk _ _ _ _ (c.base ⊓ d.base) _ _
    congr 1
  have h₁ : Form.point w d y 0 = Form.point w (d.cut c.base) y 0 :=
    (Form.point_cut w d c.base hd hc trivial 0).symm
  have h₂ : Form.point w (c.cut d.base) y 0 = Form.point w c y 0 :=
    Form.point_cut w c d.base hc hd trivial 0
  refine (Form.point_eq w d le_top hd 0).symm.trans (h₁.trans (Eq.trans ?_ h₂))
  exact eq_of_heq (congr_arg_heq (fun a : (trivialData E M 𝐞).Display ↦ Form.point w a y 0) h)

/-- The product with a scalar form of type `(1, 1)`. -/
private def scalarWedge (θ : typedForms E M 1 1) (p q : ℕ) : P.Form ⊤ p q →ₗ[ℂ] P.Form ⊤ (p + 1) (q + 1) where
  toFun v := ⟨((scalarBase P θ).wedge (P.asMixed ⊤ p q v)).val,
    ((scalarBase P θ).wedge (P.asMixed ⊤ p q v)).property, fun a ha i ↦ by
      have h := Connection.wedge_degree
        (((formEquiv 𝐞 1 1).symm θ).property.2 (ScalarForm.display a) le_top 0) (v.property.2 a ha i)
      rw [add_comm 1, add_comm 1] at h
      exact h⟩
  map_add' v w := Subtype.ext (funext fun _ ↦ funext fun _ ↦ mul_add _ _ _)
  map_smul' c v := Subtype.ext (funext fun _ ↦ funext fun _ ↦ mul_smul_comm c _ _)

/-- At a point the product acts on each component. -/
private theorem point_scalarWedge (θ : typedForms E M 1 1) (v : P.Form ⊤ p q) (f : P.Frame T) {y : M}
    (hy : y ∈ T) (i : Fin r) : (Form.point (scalarWedge θ p q v) (frameDisplay f y) y i : Alg 𝐧) =
      scalarPoint θ y * Form.point v (frameDisplay f y) y i := by
  have hd := mem_frameDisplay f hy
  refine (Form.point_eq _ (frameDisplay f y) le_top hd i).trans ?_
  refine Eq.trans ?_ (congrArg₂ (· * ·) (evaluate_scalarBase θ f hy)
    (Form.point_eq v (frameDisplay f y) le_top hd i).symm)
  exact wedge_eval _ _ _

private theorem baseMetric_frameDisplay (g : HermitianMetric E M) (f : P.Frame T) (y : M) :
    ((frameDisplay f y).baseMetric g.toFundamental).m (𝐞 (chartAt E y y)) = g.toFundamental.val y :=
  (congrFun (baseEntries_eq (b := ANNSComparison.pure E M 𝐞) g.toFundamental _) _).trans
    ((ANNSComparison.pure E M 𝐞).matrix_self g.toFundamental.val y)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- At a point the adjoint acts on each component. -/
private theorem point_typedLower (g : HermitianMetric E M) (v : P.Form ⊤ (p + 1) (q + 1)) (f : P.Frame T)
    {y : M} (hy : y ∈ T) (i : Fin r) :
    (Form.point (typedLower g.toFundamental p q v) (frameDisplay f y) y i : Alg 𝐧) =
      FiberHodge.lower (g.toFundamental.val y) (Form.point v (frameDisplay f y) y i) := by
  have hd := mem_frameDisplay f hy
  let d := frameDisplay f y
  let z : d.domain := ⟨d.e y, d.to_domain hd⟩
  let u : P.MixedForm ⊤ := P.asMixed ⊤ (p + 1) (q + 1) v
  have h : Hodge.values (Hodge.lowerE g.toFundamental P ⊤ u) ⟨d, le_top⟩ z i =
      FiberHodge.lower ((d.baseMetric g.toFundamental).m z.val) (Hodge.values u ⟨d, le_top⟩ z i) :=
    congrFun (Hodge.lower_values g.toFundamental u ⟨d, le_top⟩ z) i
  have hm : (d.baseMetric g.toFundamental).m z.val = g.toFundamental.val y :=
    baseMetric_frameDisplay g f y
  rw [hm] at h
  have h₁ : Hodge.values u ⟨d, le_top⟩ z i = Form.point v d y i := (Form.point_eq v d le_top hd i).symm
  rw [h₁] at h
  exact (Form.point_eq _ d le_top hd i).trans h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The adjoint is zero on forms of type `(0, q)` and `(p, 0)`. -/
private theorem point_lower_eq_zero (g : HermitianMetric E M) (v : P.Form ⊤ p q) (f : P.Frame T)
    {y : M} (hy : y ∈ T) (h : p = 0 ∨ q = 0) (i : Fin r) :
    FiberHodge.lower (g.toFundamental.val y) (Form.point v (frameDisplay f y) y i : Alg 𝐧) = 0 := by
  have hd := mem_frameDisplay f hy
  let d := frameDisplay f y
  let z : d.domain := ⟨d.e y, d.to_domain hd⟩
  let u : P.MixedForm ⊤ := P.asMixed ⊤ p q v
  have h₀ : Hodge.values (Hodge.lowerE g.toFundamental P ⊤ u) ⟨d, le_top⟩ z i =
      FiberHodge.lower ((d.baseMetric g.toFundamental).m z.val) (Hodge.values u ⟨d, le_top⟩ z i) :=
    congrFun (Hodge.lower_values g.toFundamental u ⟨d, le_top⟩ z) i
  have hm : (d.baseMetric g.toFundamental).m z.val = g.toFundamental.val y :=
    baseMetric_frameDisplay g f y
  have h₁ : Hodge.values u ⟨d, le_top⟩ z i = Form.point v d y i := (Form.point_eq v d le_top hd i).symm
  have h₂ : Hodge.lowerE g.toFundamental P ⊤ u = 0 := Hodge.lower_zero g.toFundamental v.property.2 h
  rw [hm, h₁, h₂] at h₀
  exact h₀.symm.trans (map_zero (evaluate (n := 𝐧) d.domain z.val))

/-- The element given by the fundamental form is the form of the metric matrix. -/
private theorem scalarPoint_fundamental (g : HermitianMetric E M) (y : M) :
    scalarPoint (⟨g.complexFundamentalForm, g.isOfType_complexFundamentalForm⟩ : typedForms E M 1 1) y =
      ppForm OneOne.singleRow (g.toFundamental.val y) := by
  rw [g.ppForm_toFundamental]
  rfl

/-- The coordinates of a form with values in the product bundle, in the image of the preferred frame. -/
private theorem point_trivial (w : (trivialData E M 𝐞).Form ⊤ p q) (y : M) :
    (Form.point w (BundleTransport.sendDisplay (trivialIso E M)
      (frameDisplay (recoveredFrame (LineCocycle.trivial E M) y) y)) y 0 : Alg 𝐧) =
        Form.point w (pointDisplay 𝐞 y) y 0 := by
  let a : (trivialData E M 𝐞).Display := pointDisplay 𝐞 y
  let b := BundleTransport.sendDisplay (trivialIso E M)
    (frameDisplay (recoveredFrame (LineCocycle.trivial E M) y) y)
  have ha : y ∈ a.base := mem_pointDisplay 𝐞 (mem_chart_source E y)
  have hb : y ∈ b.base := mem_frameDisplay _ (Opens.mem_top y)
  have hc : a.coefficient b 0 0 y = 1 := by
    change ((trivialData E M 𝐞).localFrame ()).read y (b.frame.write y (Pi.single 0 1)) 0 = 1
    rw [show b.frame.write y (Pi.single 0 1) = (Pi.single 0 1 : H 1) from
      (BundleTransport.sendFrame_write _ _ y _).trans (trivialIso_recoveredFrame y y),
      HermitianMetric.localFrame_read, Pi.single_eq_same]
  have hj : Jacobian.hol (a.coords b) (a.e y) = (1 : Matrix (Fin 𝐧) (Fin 𝐧) ℂ) := by
    have he : a.coords b =ᶠ[nhds (a.e y)] id := by
      filter_upwards [a.e.open_target.mem_nhds (a.e.map_source (a.source ha))] with z hz
      exact a.e.right_inv hz
    rw [Jacobian.hol, he.fderiv_eq]
    exact Jacobian.hol_id _
  have h := Form.point_change w a b ha hb trivial 0
  rw [Fin.sum_univ_one, hc, one_smul, hj] at h
  exact (h.trans (back_one _)).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The curvature operator at a point, for the element of the exterior algebra given by `i Θ`. -/
private theorem point_curvatureA {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
    {P : Presentation (coordinateAtlas E M 𝐞) V 1} (h : P.Metric) (g : HermitianMetric E M)
    (f : P.Frame T) {y : M} (hy : y ∈ T) (c : Alg 𝐧)
    (hc : evaluate (n := 𝐧) (frameDisplay f y).domain (𝐞 (chartAt E y y))
      (Complex.I • h.lineTheta (frameDisplay f y)) = c) (v : P.Form ⊤ p q) :
    (Form.point (Hodge.curvatureA g.toFundamental h ⊤ p q v) (frameDisplay f y) y 0 : Alg 𝐧) =
      c * FiberHodge.lower (g.toFundamental.val y) (Form.point v (frameDisplay f y) y 0) -
        FiberHodge.lower (g.toFundamental.val y) (c * Form.point v (frameDisplay f y) y 0) := by
  have hd := mem_frameDisplay f hy
  let d := frameDisplay f y
  let z : d.domain := ⟨d.e y, d.to_domain hd⟩
  let b : P.Inside ⊤ := ⟨d, le_top⟩
  have hm : (d.baseMetric g.toFundamental).m z.val = g.toFundamental.val y :=
    baseMetric_frameDisplay g f y
  let w : Alg 𝐧 := Form.point v d y 0
  let e : FiberHodge.Coeff 𝐧 1 := Hodge.values (P.asMixed ⊤ p q v) b z
  have he : e 0 = w := (Form.point_eq v d le_top hd 0).symm
  let S : Matrix (Fin 1) (Fin 1) (Alg 𝐧) := Hodge.thetaValue h b z
  have hS : Complex.I • S 0 0 = c :=
    ((evaluate (n := 𝐧) d.domain z.val).map_smul _ _).symm.trans hc
  have h₁ : Hodge.fiberA (g.toFundamental.val y) S e 0 =
      c * FiberHodge.lower (g.toFundamental.val y) w -
        FiberHodge.lower (g.toFundamental.val y) (c * w) := by
    change Complex.I • ((∑ j, S 0 j * FiberHodge.lower _ (e j)) -
      FiberHodge.lower _ (∑ j, S 0 j * e j)) = _
    rw [Fin.sum_univ_one, Fin.sum_univ_one, smul_sub, ← map_smul, ← smul_mul_assoc,
      ← smul_mul_assoc, hS, he]
  refine (Form.point_eq _ d le_top hd 0).trans
    ((congrFun (Hodge.curvatureA_value g.toFundamental h v b z) 0).trans ?_)
  rw [hm]
  exact h₁

/-- Forms agree if their components in some frame agree at each point. -/
private theorem frame_ext {v w : P.Form ⊤ p q} (H : ∀ y : M, ∃ (T : Opens M) (f : P.Frame T), y ∈ T ∧
    ∀ i, (Form.point v (frameDisplay f y) y i : Alg 𝐧) = Form.point w (frameDisplay f y) y i) :
    v = w := by
  refine Form.point_ext fun a y ha _ i ↦ ?_
  obtain ⟨T, f, hy, hf⟩ := H y
  have hd := mem_frameDisplay f hy
  rw [Form.point_change v a (frameDisplay f y) ha hd trivial,
    Form.point_change w a (frameDisplay f y) ha hd trivial]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun t ↦ a.coefficient (frameDisplay f y) i j y •
    Bidegree.back (Jacobian.hol (a.coords (frameDisplay f y)) (a.e y)) t) (hf j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The inner product at a point in terms of the components in a frame. -/
private theorem point_inner (h : P.Metric) (g : HermitianMetric E M) (v w : P.Form ⊤ p q) (f : P.Frame T)
    {y : M} (hy : y ∈ T) :
    Hodge.point g.toFundamental h (P.asMixed ⊤ p q v) (P.asMixed ⊤ p q w) y =
      ∑ j, ∑ i, h.form y (f.write y (Pi.single j 1)) (f.write y (Pi.single i 1)) *
        FiberHodge.metricGram (g.toFundamental.val y) (Form.point v (frameDisplay f y) y j)
          (Form.point w (frameDisplay f y) y i) := by
  have hd := mem_frameDisplay f hy
  let d := frameDisplay f y
  let z : d.domain := ⟨d.e y, d.to_domain hd⟩
  have hz : d.e.symm z.val = y := d.e.left_inv (d.source hd)
  refine (Hodge.point_chart g.toFundamental h _ _ ⟨d, le_top⟩ hd).trans ?_
  have hm : (d.baseMetric g.toFundamental).m z.val = g.toFundamental.val y :=
    baseMetric_frameDisplay g f y
  have hv (v : P.Form ⊤ p q) (j : Fin r) : Hodge.values (P.asMixed ⊤ p q v) ⟨d, le_top⟩ z j =
      Form.point v d y j := (Form.point_eq v d le_top hd j).symm
  have hM (i j : Fin r) : evalM z r (h.M d) i j =
      h.form y (f.write y (Pi.single j 1)) (f.write y (Pi.single i 1)) := by
    rw [evalM_apply]
    refine (h.gram_apply d z j i).trans ?_
    rw [hz]
    rfl
  change FiberHodge.fiber ((d.baseMetric g.toFundamental).m z.val) (evalM z r (h.M d)) _ _ = _
  rw [hm, FiberHodge.fiber]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hM, hv, hv]

end Point

/-! ### Operators on forms with values in a bundle -/

section General
variable {N : SheafOfModules.{0} (holomorphicStructureSheaf E M)} {r : ℕ} (hf : HasLocalFrames N r)

/-- The product `θ ∧ v` of a scalar form of type `(1, 1)` and a form with values in the bundle of `N`.
For a line bundle its values are given by `LineCocycle.formValue_bundleWedge`. -/
def bundleWedge (θ : typedForms E M 1 1) (p q : ℕ) :
    bundleForms E M N hf p q →ₗ[ℂ] bundleForms E M N hf (p + 1) (q + 1) := scalarWedge θ p q

namespace HermitianMetric
variable (g : HermitianMetric E M)

/-- The product with the fundamental form, on forms with values in the bundle of `N`. On the values of
forms in a line bundle it is the scalar operator `lefschetz`, by `LineCocycle.formValue_bundleWedge` and
`lefschetz_apply`. -/
def bundleLefschetz (p q : ℕ) :
    bundleForms E M N hf p q →ₗ[ℂ] bundleForms E M N hf (p + 1) (q + 1) :=
  bundleWedge hf ⟨g.complexFundamentalForm, g.isOfType_complexFundamentalForm⟩ p q

/-- The product with the fundamental form in terms of `bundleWedge`. -/
theorem bundleLefschetz_apply (v : bundleForms E M N hf p q) : g.bundleLefschetz hf p q v =
    bundleWedge hf ⟨g.complexFundamentalForm, g.isOfType_complexFundamentalForm⟩ p q v := by
  rw [bundleLefschetz]

/-- The adjoint `Λ` of the product with the fundamental form, on forms with values in the bundle of
`N`. It is the adjoint at every point by `bundlePointwiseInner_bundleLefschetz`, for every metric on
the bundle. -/
def bundleLefschetzAdjoint (p q : ℕ) :
    bundleForms E M N hf (p + 1) (q + 1) →ₗ[ℂ] bundleForms E M N hf p q :=
  typedLower g.toFundamental p q

/-- The inner product at a point of forms with values in the bundle of `N`, for the two metrics. It
is linear in the first form and conjugate-linear in the second. -/
def bundlePointwiseInner (h : BundleMetric E M N hf) (v w : bundleForms E M N hf p q) (x : M) : ℂ :=
  Hodge.point g.toFundamental h ((framedBundle E M 𝐞 N hf).data.asMixed ⊤ p q v)
    ((framedBundle E M 𝐞 N hf).data.asMixed ⊤ p q w) x

/-- At every point `Λ` is the adjoint of the product with the fundamental form. -/
theorem bundlePointwiseInner_bundleLefschetz (h : BundleMetric E M N hf)
    (v : bundleForms E M N hf p q) (w : bundleForms E M N hf (p + 1) (q + 1)) (x : M) :
    g.bundlePointwiseInner hf h (g.bundleLefschetz hf p q v) w x =
      g.bundlePointwiseInner hf h v (g.bundleLefschetzAdjoint hf p q w) x := by
  let P := (framedBundle E M 𝐞 N hf).data
  obtain ⟨i, hi⟩ := P.cover x
  let f := P.localFrame i
  have hx : x ∈ P.U i := hi
  refine (point_inner h g _ _ f hx).trans (Eq.trans ?_ (point_inner h g _ _ f hx).symm)
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
  rw [bundleLefschetz, bundleWedge, point_scalarWedge _ v f hx j, scalarPoint_fundamental,
    bundleLefschetzAdjoint, point_typedLower g w f hx k]
  exact wedgeOp_adjoint (g.toFundamental.property.1 x) _ _

end HermitianMetric
end General

section Line
variable {ι : Type*} {L : LineCocycle E M ι}

/-- The value at `x` of a form of type `(p, q)` with values in `L`, as an alternating form on the
tangent space with complex values. It is read in the preferred frame at `x`, as the values of
sections of `L`. -/
def LineCocycle.formValue (L : LineCocycle E M ι) (x : M) :
    bundleForms E M L.moduleSheaf L.hasLocalFrames p q →ₗ[ℂ] E [⋀^Fin (p + q)]→L[ℝ] ℂ where
  toFun v := (Frame.realize (n := 𝐧) (p + q)
    (Form.point v (frameDisplay (recoveredFrame L x) x) x 0)).compContinuousLinearMap
      ((𝐞).toContinuousLinearMap.restrictScalars ℝ)
  map_add' v w := by
    have h : Form.point (v + w) (frameDisplay (recoveredFrame L x) x) x 0 =
      Form.point v (frameDisplay (recoveredFrame L x) x) x 0 +
        Form.point w (frameDisplay (recoveredFrame L x) x) x 0 := map_add _ _ _
    rw [h, map_add]
    rfl
  map_smul' c v := by
    rw [Form.point_smul, map_smul]
    rfl

/-- Forms with values in `L` are equal if they have the same values. -/
theorem LineCocycle.form_ext {v w : bundleForms E M L.moduleSheaf L.hasLocalFrames p q}
    (h : ∀ x, L.formValue x v = L.formValue x w) : v = w := by
  refine frame_ext fun x ↦ ⟨_, recoveredFrame L x, L.mem_domain x, fun i ↦ ?_⟩
  have hd := mem_frameDisplay (recoveredFrame L x) (L.mem_domain x)
  rw [Subsingleton.elim i 0]
  refine realize_injective_of_type (n := 𝐧) (Form.point_degree v _ hd _root_.trivial 0)
    (Form.point_degree w _ hd _root_.trivial 0) (ContinuousAlternatingMap.ext fun t ↦ ?_)
  have ht := DFunLike.congr_fun (h x) ((𝐞).symm ∘ t)
  have he : 𝐞 ∘ (𝐞).symm ∘ t = t := funext fun i ↦ (𝐞).apply_symm_apply _
  change Frame.realize (n := 𝐧) (p + q) _ (𝐞 ∘ (𝐞).symm ∘ t) =
    Frame.realize (n := 𝐧) (p + q) _ (𝐞 ∘ (𝐞).symm ∘ t) at ht
  rwa [he] at ht

/-- The values of `θ ∧ v` are the exterior products of the values. -/
theorem LineCocycle.formValue_bundleWedge (θ : typedForms E M 1 1)
    (v : bundleForms E M L.moduleSheaf L.hasLocalFrames p q) (x : M)
    (t : Fin (p + 1 + (q + 1)) → E) :
    L.formValue x (bundleWedge L.hasLocalFrames θ p q v) t =
      complexWedge (θ.val.val x) (L.formValue x v) (t ∘ Fin.cast (by omega)) := by
  have hx := L.mem_domain x
  have hd := mem_frameDisplay (recoveredFrame L x) hx
  have hk : 1 + 1 + (p + q) = p + 1 + (q + 1) := by omega
  have h₁ := mem_exteriorPower_of_type (scalarPoint_type θ x)
  have h₂ := mem_exteriorPower_of_type (Form.point_degree v _ hd _root_.trivial 0)
  change Frame.realize (n := 𝐧) (p + 1 + (q + 1)) _ (𝐞 ∘ t) = _
  rw [bundleWedge, point_scalarWedge θ v _ hx 0, realize_cast hk]
  refine (DFunLike.congr_fun (complexWedge_comp 𝐞 h₁ h₂) _).symm.trans ?_
  refine congrArg (fun φ ↦ complexWedge φ (L.formValue x v) (t ∘ Fin.cast hk)) ?_
  exact ContinuousAlternatingMap.ext fun u ↦ realize_scalarPoint θ x u

set_option maxRecDepth 4096 in
/-- The operator `Λ` on forms with values in `L` is the scalar operator `lefschetzAdjoint` on the
values: if `φ` is a scalar form with the value of `v` at `x`, then the values of `Λv` and `Λφ` at `x`
agree. -/
theorem LineCocycle.formValue_bundleLefschetzAdjoint (g : HermitianMetric E M)
    (v : bundleForms E M L.moduleSheaf L.hasLocalFrames (p + 1) (q + 1)) (x : M)
    (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (p + q + 2))
    (hφ : ∀ t, φ.val x t = L.formValue x v (t ∘ Fin.cast (by omega))) :
    L.formValue x (g.bundleLefschetzAdjoint L.hasLocalFrames p q v) = (g.lefschetzAdjoint φ).val x := by
  have hx := L.mem_domain x
  have hd := mem_frameDisplay (recoveredFrame L x) hx
  let w : Alg 𝐧 := Form.point v (frameDisplay (recoveredFrame L x) x) x 0
  have hk : p + 1 + (q + 1) = p + q + 2 := by omega
  have hw : w ∈ ⋀[ℂ]^(p + q + 2) (Bidegree.Letters 𝐧) := by
    have h := mem_exteriorPower_of_type (Form.point_degree v _ hd _root_.trivial 0)
    rwa [hk] at h
  have hr : Frame.realize (n := 𝐧) (p + q + 2) (mixedPoint (totalCoordinates (p + q + 2) φ) x) =
      Frame.realize (n := 𝐧) (p + q + 2) w := by
    refine ContinuousAlternatingMap.ext fun t ↦ ?_
    have he : 𝐞 ∘ (𝐞).symm ∘ t = t := funext fun i ↦ (𝐞).apply_symm_apply _
    rw [← he, (mixedPoint_total φ x).2, hφ, realize_cast hk]
    rfl
  have h₁ : mixedPoint (totalCoordinates (p + q + 2) φ) x = w :=
    (encode_realize (mixedPoint_total φ x).1).symm.trans
      ((congrArg Frame.encode hr).trans (encode_realize hw))
  have h₂ : mixedPoint (Hodge.lowerE g.toFundamental (trivialData E M 𝐞) ⊤
      (totalCoordinates (p + q + 2) φ)) x = FiberHodge.lower (g.toFundamental.val x) w :=
    (g.mixedPoint_symbol FiberHodge.Natural.down _ x).trans
      (congrArg (FiberHodge.lower (g.toFundamental.val x)) h₁)
  have h₃ : mixedPoint (totalCoordinates (p + q) (g.lefschetzAdjoint φ)) x =
      Form.point (g.bundleLefschetzAdjoint L.hasLocalFrames p q v)
        (frameDisplay (recoveredFrame L x) x) x 0 :=
    (congrArg (fun u ↦ mixedPoint u x) (HermitianMetric.totalCoordinates_descend _ _ φ)).trans
      (h₂.trans (point_typedLower g v _ hx 0).symm)
  refine ContinuousAlternatingMap.ext fun t ↦ ?_
  refine Eq.trans ?_ ((mixedPoint_total (g.lefschetzAdjoint φ) x).2 t)
  exact congrArg (fun u ↦ Frame.realize (n := 𝐧) (p + q) u (𝐞 ∘ t)) h₃.symm

/-- **The metric of a weight.** Let `b` be an orthonormal basis of the tangent space at `x`. The inner
product at `x` of two forms with values in `L` is `exp (2 u(x))` times the inner product
`∑ v(b_J) conj w(b_J)` of their values, where `u` is the weight in the preferred frame at `x`. For
sections, that is, for `p = q = 0`, this is `exp (2 u(x)) c c̄'`. -/
theorem SurfaceAnalysis.Curvature.Weight.bundlePointwiseInner_bundleMetric (a : Weight L)
    (g : HermitianMetric E M) (v w : bundleForms E M L.moduleSheaf L.hasLocalFrames p q) (x : M)
    (b : Fin (𝐧 * 2) → E) (hb : ∀ l m, g.inner x (b l) (b m) = if l = m then 1 else 0) :
    g.bundlePointwiseInner L.hasLocalFrames a.bundleMetric v w x =
      Real.exp (2 * a.u (L.indexAt x) x) * ∑ J : Fin (p + q) ↪o Fin (𝐧 * 2),
        L.formValue x v (b ∘ J) * conj (L.formValue x w (b ∘ J)) := by
  have hx := L.mem_domain x
  have hd := mem_frameDisplay (recoveredFrame L x) hx
  refine (point_inner (recoveredMetric a) g v w (recoveredFrame L x) hx).trans ?_
  rw [Fin.sum_univ_one, Fin.sum_univ_one, recoveredMetric_form]
  refine congrArg _ ?_
  refine Lefschetz.metricGram_eq_sum_frame (g.toFundamental.property.1 x) (𝐞 ∘ b) (fun l m ↦ ?_)
    (mem_exteriorPower_of_type (Form.point_degree v _ hd _root_.trivial 0))
    (mem_exteriorPower_of_type (Form.point_degree w _ hd _root_.trivial 0))
  refine (g.realInner_toFundamental x (b l) (b m)).trans ?_
  rw [hb]
  split_ifs <;> simp

variable [T2Space M]

/-- The curvature form of a metric on `L` as a complex-valued form of type `(1, 1)`. -/
def SurfaceAnalysis.Curvature.Weight.curvatureForm (a : Weight L) : typedForms E M 1 1 :=
  ⟨TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM a.form,
    HermitianMetric.isOfType_one_one_of_invariant a.form fun x v w ↦ a.invariant x v w⟩

/-- The values of `curvatureForm` are those of `Weight.form`. -/
theorem SurfaceAnalysis.Curvature.Weight.curvatureForm_apply (a : Weight L) (x : M)
    (t : Fin 2 → E) : a.curvatureForm.val.val x t = (a.form.val x t : ℂ) := by
  rw [curvatureForm, TauCeti.SmoothForm.coe_mapCoeff, TauCeti.RoughForm.mapCoeff_apply]
  rfl

private theorem curvature_element (a : Weight L) (x : M) :
    evaluate (n := 𝐧) (frameDisplay (recoveredFrame L x) x).domain (𝐞 (chartAt E x x))
      (Complex.I • (recoveredMetric a).lineTheta (frameDisplay (recoveredFrame L x) x)) =
        scalarPoint a.curvatureForm x := by
  have hx := L.mem_domain x
  have hz := (frameDisplay (recoveredFrame L x) x).to_domain (mem_frameDisplay _ hx)
  refine realize_injective_of_type (n := 𝐧)
    (WithFrame.evaluate_type (Submodule.smul_mem _ _ ((recoveredMetric a).lineTheta_type _)) hz)
    (scalarPoint_type _ x) (ContinuousAlternatingMap.ext fun t ↦ ?_)
  have ht : t = 𝐞 ∘ ![(𝐞).symm (t 0), (𝐞).symm (t 1)] := by
    funext i
    fin_cases i <;> simp
  rw [ht]
  refine Eq.trans ?_ (realize_scalarPoint a.curvatureForm x _).symm
  rw [a.curvatureForm_apply]
  refine Eq.trans ?_ (realize_recoveredMetric a x _ _)
  refine congrArg _ (funext fun i ↦ ?_)
  fin_cases i <;> rfl

namespace HermitianMetric
variable (g : HermitianMetric E M) (a : Weight L)

/-- **The curvature operator of a line bundle** is `v ↦ θ ∧ Λv - Λ(θ ∧ v)`, where `θ` is the curvature
form `-2i ∂∂̄u` of the metric. This is the case of types `(p + 1, q + 1)`. In the other types `Λv` is
zero, see `bundleCurvatureOperator_apply_of_eq_zero`. -/
theorem bundleCurvatureOperator_apply
    (v : bundleForms E M L.moduleSheaf L.hasLocalFrames (p + 1) (q + 1)) :
    g.bundleCurvatureOperator L.hasLocalFrames a.bundleMetric (p + 1) (q + 1) v =
      bundleWedge L.hasLocalFrames a.curvatureForm p q
          (g.bundleLefschetzAdjoint L.hasLocalFrames p q v) -
        g.bundleLefschetzAdjoint L.hasLocalFrames (p + 1) (q + 1)
          (bundleWedge L.hasLocalFrames a.curvatureForm (p + 1) (q + 1) v) := by
  have hc (x : M) := curvature_element a x
  refine frame_ext fun x ↦ ⟨_, recoveredFrame L x, L.mem_domain x, fun i ↦ ?_⟩
  have hx := L.mem_domain x
  rw [Subsingleton.elim i 0]
  refine (point_curvatureA (recoveredMetric a) g (recoveredFrame L x) hx _ (hc x) v).trans ?_
  refine Eq.trans ?_ (map_sub (evaluate (n := 𝐧) _ _) _ _).symm
  refine congrArg₂ (· - ·) ?_ ?_
  · refine ((point_scalarWedge _ _ (recoveredFrame L x) hx 0).trans ?_).symm
    exact congrArg (scalarPoint a.curvatureForm x * ·) (point_typedLower g v _ hx 0)
  · refine ((point_typedLower g _ (recoveredFrame L x) hx 0).trans ?_).symm
    exact congrArg (FiberHodge.lower (g.toFundamental.val x)) (point_scalarWedge _ v _ hx 0)

/-- For `p = 0` or `q = 0` the curvature operator is `v ↦ -Λ(θ ∧ v)`. -/
theorem bundleCurvatureOperator_apply_of_eq_zero (h : p = 0 ∨ q = 0)
    (v : bundleForms E M L.moduleSheaf L.hasLocalFrames p q) :
    g.bundleCurvatureOperator L.hasLocalFrames a.bundleMetric p q v =
      -g.bundleLefschetzAdjoint L.hasLocalFrames p q
        (bundleWedge L.hasLocalFrames a.curvatureForm p q v) := by
  have hc (x : M) := curvature_element a x
  refine frame_ext fun x ↦ ⟨_, recoveredFrame L x, L.mem_domain x, fun i ↦ ?_⟩
  have hx := L.mem_domain x
  have hd := mem_frameDisplay (recoveredFrame L x) hx
  rw [Subsingleton.elim i 0]
  refine (point_curvatureA (recoveredMetric a) g (recoveredFrame L x) hx _ (hc x) v).trans ?_
  rw [point_lower_eq_zero g v _ hx h 0, mul_zero, zero_sub]
  refine Eq.trans ?_ (map_neg (evaluate (n := 𝐧) _ _) _).symm
  refine congrArg Neg.neg ((point_typedLower g _ (recoveredFrame L x) hx 0).trans ?_).symm
  exact congrArg (FiberHodge.lower (g.toFundamental.val x)) (point_scalarWedge _ v _ hx 0)

end HermitianMetric
end Line

section Trivial
variable (E M)

/-- The metric on the trivial line bundle for which the constant section `1` has norm one. -/
def trivialWeight : Weight (LineCocycle.trivial E M) where
  u _ _ := 0
  smooth _ _ _ := contMDiffAt_const
  glue _ _ _ _ _ := by simp [LineCocycle.trivial]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The weight of `trivialWeight` is zero. -/
theorem trivialWeight_u (i : Unit) (x : M) : (trivialWeight E M).u i x = 0 := by
  rw [trivialWeight]

/-- Forms with values in the trivial line bundle as scalar forms. The values are those of `formValue`,
by `trivialFormEquiv_apply`. -/
def trivialFormEquiv (p q : ℕ) :
    bundleForms E M (LineCocycle.trivial E M).moduleSheaf (LineCocycle.trivial E M).hasLocalFrames p q
      ≃ₗ[ℂ] typedForms E M p q :=
  (pullForm (trivialIso E M) p q).symm ≪≫ₗ formEquiv 𝐞 p q

variable {E M}

/-- The value of the scalar form at a point is the value of the form with values in the line bundle. -/
theorem trivialFormEquiv_apply
    (v : bundleForms E M (LineCocycle.trivial E M).moduleSheaf (LineCocycle.trivial E M).hasLocalFrames p q)
    (x : M) : (trivialFormEquiv E M p q v).val.val x = (LineCocycle.trivial E M).formValue x v := by
  let w := (pullForm (trivialIso E M) p q).symm v
  refine ContinuousAlternatingMap.ext fun t ↦ ?_
  change Frame.realize (n := 𝐧) (p + q) (Form.point w (pointDisplay 𝐞 x) x 0) (𝐞 ∘ t) = _
  rw [← point_trivial w x]
  refine congrArg (fun u ↦ Frame.realize (n := 𝐧) (p + q) u (𝐞 ∘ t)) ?_
  refine (pullForm_point (trivialIso E M) w _ (mem_frameDisplay _ (Opens.mem_top x)) 0).symm.trans ?_
  exact congrArg (fun u ↦ Form.point u (frameDisplay (recoveredFrame (LineCocycle.trivial E M) x) x) x 0)
    ((pullForm (trivialIso E M) p q).apply_symm_apply v)

/-- For the trivial line bundle with weight zero the inner product at a point is that of the scalar
forms, given by the same sum as in `HermitianMetric.point_eq_sum`. -/
theorem HermitianMetric.bundlePointwiseInner_trivialWeight (g : HermitianMetric E M)
    (v w : bundleForms E M (LineCocycle.trivial E M).moduleSheaf (LineCocycle.trivial E M).hasLocalFrames p q)
    (x : M) (b : Fin (𝐧 * 2) → E) (hb : ∀ l m, g.inner x (b l) (b m) = if l = m then 1 else 0) :
    g.bundlePointwiseInner _ (trivialWeight E M).bundleMetric v w x =
      ∑ J : Fin (p + q) ↪o Fin (𝐧 * 2), (trivialFormEquiv E M p q v).val.val x (b ∘ J) *
        conj ((trivialFormEquiv E M p q w).val.val x (b ∘ J)) := by
  rw [(trivialWeight E M).bundlePointwiseInner_bundleMetric g v w x b hb, trivialWeight_u, mul_zero,
    Real.exp_zero, Complex.ofReal_one, one_mul, trivialFormEquiv_apply, trivialFormEquiv_apply]
  rfl

namespace HermitianMetric
variable [CompactSpace M] [T2Space M] (g : HermitianMetric E M)

omit [CompactSpace M] [T2Space M] in
private theorem trivialFormEquiv_laplace
    (v : bundleForms E M (LineCocycle.trivial E M).moduleSheaf (LineCocycle.trivial E M).hasLocalFrames p q) :
    trivialFormEquiv E M p q (g.bundleLaplacian _ (trivialWeight E M).bundleMetric p q v) =
      formEquiv 𝐞 p q (Hodge.laplace g.toFundamental (constantMetric E M) ⊤ p q
        ((formEquiv 𝐞 p q).symm (trivialFormEquiv E M p q v))) := by
  let d := trivialIso E M
  have hm : (trivialWeight E M).bundleMetric = pullMetric d (constantMetric E M) :=
    recoveredMetric_trivial (trivialWeight E M) fun _ _ ↦ rfl
  have hv : (formEquiv 𝐞 p q).symm (trivialFormEquiv E M p q v) = (pullForm d p q).symm v :=
    (formEquiv 𝐞 p q).symm_apply_apply _
  rw [hv, hm]
  refine congrArg (formEquiv 𝐞 p q) ((LinearEquiv.symm_apply_eq _).mpr ?_)
  refine Eq.trans ?_ (pullForm_laplace g.toFundamental d (constantMetric E M) _).symm
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- On forms of type `(p, 0)` with values in the trivial line bundle, the Laplacian is `∂̄*∂̄`. -/
theorem trivialFormEquiv_bundleLaplacian_zero
    (v : bundleForms E M (LineCocycle.trivial E M).moduleSheaf (LineCocycle.trivial E M).hasLocalFrames p 0) :
    trivialFormEquiv E M p 0 (g.bundleLaplacian _ (trivialWeight E M).bundleMetric p 0 v) =
      g.delBarAdjoint (typedDelBar E M p 0 (trivialFormEquiv E M p 0 v)) := by
  let w := trivialFormEquiv E M p 0 v
  refine (g.trivialFormEquiv_laplace v).trans ?_
  refine Eq.trans ?_ (congrArg (fun u ↦ formEquiv 𝐞 p 0 (Hodge.dagger g.toFundamental
    (constantMetric E M) p 0 u)) (formEquiv_symm_typedDelBar w)).symm
  refine congrArg (formEquiv 𝐞 p 0) (Subtype.ext ?_)
  let u := (formEquiv 𝐞 p 0).symm w
  have h : Hodge.antiDag g.toFundamental (constantMetric E M) ⊤
      ((trivialData E M 𝐞).asMixed ⊤ p 0 u) = 0 :=
    Hodge.antiDag_zero g.toFundamental (constantMetric E M) u.property.2
  have h₁ : Hodge.box g.toFundamental (constantMetric E M) ⊤ ((trivialData E M 𝐞).asMixed ⊤ p 0 u) =
      Hodge.antiDag g.toFundamental (constantMetric E M) ⊤
        (Hodge.anti (trivialData E M 𝐞) ⊤ ((trivialData E M 𝐞).asMixed ⊤ p 0 u)) := by
    rw [Hodge.box, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, h, map_zero,
      zero_add]
  exact congrArg (fun u : (trivialData E M 𝐞).MixedForm ⊤ ↦ u.val) h₁

/-- On forms with values in the trivial line bundle with the metric of weight zero, the Laplacian is
the scalar Laplacian `∂̄∂̄* + ∂̄*∂̄`. -/
theorem trivialFormEquiv_bundleLaplacian
    (v : bundleForms E M (LineCocycle.trivial E M).moduleSheaf (LineCocycle.trivial E M).hasLocalFrames
      p (q + 1)) :
    trivialFormEquiv E M p (q + 1) (g.bundleLaplacian _ (trivialWeight E M).bundleMetric p (q + 1) v) =
      typedDelBar E M p q (g.delBarAdjoint (trivialFormEquiv E M p (q + 1) v)) +
        g.delBarAdjoint (typedDelBar E M p (q + 1) (trivialFormEquiv E M p (q + 1) v)) := by
  let w := trivialFormEquiv E M p (q + 1) v
  refine (g.trivialFormEquiv_laplace v).trans ?_
  let u := (formEquiv 𝐞 p (q + 1)).symm w
  let D := Hodge.dagger g.toFundamental (constantMetric E M)
  have h₁ : typedDelBar E M p q (g.delBarAdjoint w) =
      formEquiv 𝐞 p (q + 1) ((trivialData E M 𝐞).dbar ⊤ p q (D p q u)) :=
    ((LinearEquiv.symm_apply_eq _).mp (formEquiv_symm_typedDelBar _)).trans
      (congrArg (fun v ↦ formEquiv 𝐞 p (q + 1) ((trivialData E M 𝐞).dbar ⊤ p q v))
        ((formEquiv 𝐞 p q).symm_apply_apply (D p q u)))
  have h₂ : g.delBarAdjoint (typedDelBar E M p (q + 1) w) =
      formEquiv 𝐞 p (q + 1) (D p (q + 1) ((trivialData E M 𝐞).dbar ⊤ p (q + 1) u)) :=
    congrArg (fun v ↦ formEquiv 𝐞 p (q + 1) (D p (q + 1) v)) (formEquiv_symm_typedDelBar w)
  refine Eq.trans ?_ (congrArg₂ (· + ·) h₁ h₂).symm
  refine Eq.trans ?_ (LinearEquiv.map_add (formEquiv 𝐞 p (q + 1)) _ _)
  rfl

omit [CompactSpace M] [T2Space M] in
/-- The harmonic forms with values in the trivial line bundle with the metric of weight zero are the
scalar harmonic forms. -/
theorem map_bundleHarmonicForms_trivialWeight :
    (g.bundleHarmonicForms _ (trivialWeight E M).bundleMetric p q).map
      (trivialFormEquiv E M p q).toLinearMap = g.harmonicForms p q := by
  ext φ
  rw [Submodule.mem_map_equiv, mem_bundleHarmonicForms_iff, mem_harmonicForms_iff,
    ← (trivialFormEquiv E M p q).map_eq_zero_iff, g.trivialFormEquiv_laplace,
    LinearEquiv.apply_symm_apply, LinearEquiv.map_eq_zero_iff]
  exact LinearMap.mem_ker.symm

end HermitianMetric
end Trivial
end ComplexGeometry
