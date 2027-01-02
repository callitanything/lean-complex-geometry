module

public import ComplexGeometry.Analysis.Dolbeault.SectionOperator
public import ComplexGeometry.Analysis.Dolbeault.FirstOrderBridge
import ComplexGeometry.Analysis.Dolbeault.ChartSmooth

/-!
# First-jet vanishing for the actual smooth-section operator

A global scalar with vanishing value and first derivative annihilates the
transported Dolbeault operator at the point.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Filter Set IsManifold
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
open ComplexGeometry.FrechetOperator ComplexGeometry.DolCoordinates
open ComplexGeometry.DolFirstOrder
open scoped Classical ContDiff Manifold Topology

namespace ComplexGeometry.DolFirstJet

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  (b : A.Pure n) (P : HolBundle.Presentation A V r)

/-- A manifold-smooth scalar is smooth in every ANNS display. -/
theorem scalar_smoothOn {φ : X → ℂ}
    (hφ : letI := DolbeaultRealAtlas.charted b
      ContMDiff 𝓘(ℝ,DolbeaultRealAtlas.RealModel n) 𝓘(ℝ,ℂ) ∞ φ) :
    P.SmoothOn ⊤ φ := by
  intro a
  let := DolbeaultRealAtlas.charted b
  apply (DolbeaultRealAtlas.contMDiffOn_iff_display b a.val φ).mp
  exact hφ.contMDiffOn

/-- The local representative and its zero-extended scalar read have the same derivative. -/
theorem read_fderiv_eq {φ : X → ℂ} (hφ : P.SmoothOn ⊤ φ)
    (a : P.Inside ⊤) {z : H a.val.dim} (hz : z ∈ a.val.domain) :
    fderiv ℝ (hφ.read a).val z = fderiv ℝ (φ ∘ a.val.e.symm) z := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [a.val.domain.isOpen.mem_nhds hz] with y hy
  exact hφ.read_eq a hy

/-- Transfer a zero first derivative from an arbitrary real atlas chart to
an actual complex display. This is the chart-transition chain-rule step. -/
theorem display_derivative_zero {φ : X → ℂ}
    (hφ : letI := DolbeaultRealAtlas.charted b
      ContMDiff 𝓘(ℝ,DolbeaultRealAtlas.RealModel n) 𝓘(ℝ,ℂ) ∞ φ)
    (c : OpenPartialHomeomorph X (DolbeaultRealAtlas.RealModel n))
    (hc : letI := DolbeaultRealAtlas.charted b
      c ∈ atlas (DolbeaultRealAtlas.RealModel n) X)
    (x : X) (hx : x ∈ c.source)
    (hzero : fderiv ℝ (φ ∘ c.symm) (c x) = 0)
    (a : P.Inside ⊤) (hax : x ∈ a.val.base) :
    fderiv ℝ (φ ∘ a.val.e.symm) (a.val.e x) = 0 := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  have hmax : c ∈ maximalAtlas 𝓘(ℝ,DolbeaultRealAtlas.RealModel n) ∞ X :=
    IsManifold.subset_maximalAtlas hc
  have hcAt := contMDiffAt_of_mem_maximalAtlas hmax hx
  have ht : ContDiffAt ℝ ∞ (c ∘ a.val.e.symm) (a.val.e x) :=
    (DolbeaultRealAtlas.contMDiffAt_iff_chart b a.val.admitted (a.val.source hax)).mp hcAt
  have hsym := contMDiffAt_symm_of_mem_maximalAtlas hmax (c.map_source hx)
  have hp : ContDiffAt ℝ ∞ (φ ∘ c.symm) (c x) := by
    have hh := hφ.contMDiffAt.comp (c x) hsym
    simpa only [c.left_inv hx, contMDiffAt_iff_contDiffAt] using hh
  have hevent : φ ∘ a.val.e.symm =ᶠ[nhds (a.val.e x)]
      (φ ∘ c.symm) ∘ (c ∘ a.val.e.symm) := by
    have hy : a.val.e x ∈ (a.val.e.symm.trans c).source :=
      ⟨a.val.e.map_source (a.val.source hax), by simpa [a.val.e.left_inv (a.val.source hax)] using hx⟩
    filter_upwards [(a.val.e.symm.trans c).open_source.mem_nhds hy] with y hy
    change φ (a.val.e.symm y) = φ (c.symm (c (a.val.e.symm y)))
    have hyc : a.val.e.symm y ∈ c.source := hy.2
    rw [c.left_inv hyc]
  rw [hevent.fderiv_eq, fderiv_comp]
  · simp only [Function.comp_apply, a.val.e.left_inv (a.val.source hax), hzero,
      ContinuousLinearMap.zero_comp]
  · simpa only [Function.comp_apply, a.val.e.left_inv (a.val.source hax)] using hp.differentiableAt (by simp)
  · exact ht.differentiableAt (by simp)

/-- The dbar of a product has zero value when the scalar has a zero jet. -/
theorem dbar_product_zero {φ : X → ℂ} (hφ : P.SmoothOn ⊤ φ)
    (a : P.Inside ⊤) {z : H a.val.dim} (hz : z ∈ a.val.domain)
    (hv : φ (a.val.e.symm z) = 0) (hd : fderiv ℝ (hφ.read a).val z = 0)
    {p q : ℕ} (v : P.Form ⊤ p q) :
    value z (column a (P.dbar ⊤ p q (hφ.mul v))) = 0 := by
  rw [dbar_mul_value hφ a v hz]
  rw [hφ.read_eq a hz, hv, hd]
  simp

variable [T2Space X] [CompactSpace X] {b} (g : Fundamental.Metric b) (h : P.Metric)

/-- The formal adjoint of a product has zero value under the same condition. -/
theorem dagger_product_zero {φ : X → ℂ} (hφ : P.SmoothOn ⊤ φ)
    (a : P.Inside ⊤) {z : H a.val.dim} (hz : z ∈ a.val.domain)
    (hv : φ (a.val.e.symm z) = 0) (hd : fderiv ℝ (hφ.read a).val z = 0)
    {p q : ℕ} (v : P.Form ⊤ p (q+1)) :
    value z (column a (Hodge.dagger g h p q (hφ.mul v))) = 0 := by
  rw [dagger_mul_value g h hφ a v hz]
  rw [hφ.read_eq a hz, hv, hd]
  simp

variable (p : ℕ) {Fe Fo : Type} [NormedAddCommGroup Fe] [NormedSpace ℂ Fe]
  [NormedAddCommGroup Fo] [NormedSpace ℂ Fo]
  (ee : Fe ≃L[ℂ] ProductModel (n := n) (r := r) p (fun i : Fin (n+1) ↦ evenDegree i))
  (eo : Fo ≃L[ℂ] ProductModel (n := n) (r := r) p (fun i : Fin (n+1) ↦ evenDegree i + 1))

omit [T2Space X] [CompactSpace X] in
/-- Evaluation commutes with multiplication by a smooth scalar. -/
theorem eval_mul {φ : X → ℂ} (hφ : P.SmoothOn ⊤ φ)
    (a : P.Display) (x : X) (hx : x ∈ a.base) {p q : ℕ}
    (v : P.Form ⊤ p q) :
    eval a x (hφ.mul v) = φ x • eval a x v := by
  have ha : a.base ≤ (⊤ : Opens X) := le_top
  have hp (i : Fin r) : Form.point (hφ.mul v) a x i = φ x • Form.point v a x i := by
    rw [Form.point_eq _ _ ha hx, Form.point_eq _ _ ha hx]
    change value (a.e x) (column ⟨a,ha⟩ (hφ.mul v)) i =
      φ x • value (a.e x) (column ⟨a,ha⟩ v) i
    rw [column_mul, value_scale, hφ.read_eq _ (a.to_domain hx), a.e.left_inv (a.source hx)]
    rfl
  funext i
  change coord i (fun j ↦ Form.point (hφ.mul v) a x j) = _
  rw [show (fun j ↦ Form.point (hφ.mul v) a x j) =
      φ x • (fun j ↦ Form.point v a x j) by funext j; exact hp j]
  exact map_smul _ _ _

omit [T2Space X] [CompactSpace X] in
/-- A zero column value yields zero point coordinates in that display. -/
theorem eval_zero_of_column_zero (a : P.Inside ⊤) (x : X) (hx : x ∈ a.val.base)
    {p q : ℕ} (v : P.Form ⊤ p q)
    (hv : value (a.val.e x) (column a v) = 0) : eval a.val x v = 0 := by
  have he (i : Fin r) : Form.point v a.val x i = 0 := by
    rw [Form.point_eq v a.val a.property hx]
    change value (a.val.e x) (column a v) i = 0
    exact congrFun hv i
  funext i
  change coord i (fun j ↦ Form.point v a.val x j) = 0
  rw [show (fun j ↦ Form.point v a.val x j) = 0 by funext j; exact he j]
  exact map_zero _

omit [T2Space X] [CompactSpace X] in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The finite family obtained by multiplying each form represents the
pointwise scalar product of the associated section. -/
theorem form_product_section {φ : X → ℂ} (hφ : P.SmoothOn ⊤ φ)
    (v : ∀ i : Fin (n+1), P.Form ⊤ p (evenDegree i)) (x : X) :
    formsSection b P p _ ee (fun i ↦ hφ.mul (v i)) x =
      φ x • formsSection b P p _ ee v x := by
  have hfun : (fun i ↦ eval (fixedDisplay b P x) x (hφ.mul (v i))) =
      φ x • (fun i ↦ eval (fixedDisplay b P x) x (v i)) := by
    funext i
    exact eval_mul P hφ _ x (fixedDisplay_mem b P x) (v i)
  change ee.symm (fun i ↦ eval (fixedDisplay b P x) x (hφ.mul (v i))) = _
  rw [hfun]
  exact map_smul _ _ _

/-- Every manifold-smooth pointwise scalar multiple is again a smooth section. -/
def scalarSection {φ : X → ℂ} (hφ : P.SmoothOn ⊤ φ)
    (s : smoothSections b P p (fun i : Fin (n+1) ↦ evenDegree i) ee) :
    smoothSections b P p (fun i : Fin (n+1) ↦ evenDegree i) ee :=
  formsEquivSmoothSections b P p _ ee
    (fun i ↦ hφ.mul ((formsEquivSmoothSections b P p _ ee).symm s i))

omit [T2Space X] [CompactSpace X] in
theorem scalarSection_apply {φ : X → ℂ} (hφ : P.SmoothOn ⊤ φ)
    (s : smoothSections b P p (fun i : Fin (n+1) ↦ evenDegree i) ee) (x : X) :
    (scalarSection (b := b) P p ee hφ s).val x = φ x • s.val x := by
  change formsSection b P p _ ee
      (fun i ↦ hφ.mul ((formsEquivSmoothSections b P p _ ee).symm s i)) x = _
  rw [form_product_section (b := b) P p ee hφ]
  have he := (formsEquivSmoothSections b P p _ ee).apply_symm_apply s
  exact congrArg (fun t ↦ φ x • t) (congrFun (congrArg Subtype.val he) x)

/-- Interior components of the finite form operator. -/
theorem finite_form_interior (u : ∀ i : Fin (n+1), P.Form ⊤ p (evenDegree i))
    (i : Fin (n+1)) (hi : i.val + 1 < n+1) :
    DolFinite.finiteFormOperator g h p u i =
      P.dbar ⊤ p (evenDegree i) (u i) +
      Hodge.dagger g h p (evenDegree i+1) (u ⟨i.val+1,hi⟩) := by
  exact DolFinite.finiteOperator_interior g h p u i hi

/-- The final component has no next-degree adjoint term. -/
theorem finite_form_last (u : ∀ i : Fin (n+1), P.Form ⊤ p (evenDegree i))
    (i : Fin (n+1)) (hi : i.val = n) :
    DolFinite.finiteFormOperator g h p u i = P.dbar ⊤ p (evenDegree i) (u i) := by
  exact DolFinite.finiteOperator_last g h p u i hi

/-- The actual even-to-odd operator annihilates a product at a zero first jet,
expressed in any real atlas chart at the point. -/
theorem sectionOperator_zero_jet {φ : X → ℂ}
    (hφ : letI := DolbeaultRealAtlas.charted b
      ContMDiff 𝓘(ℝ,DolbeaultRealAtlas.RealModel n) 𝓘(ℝ,ℂ) ∞ φ)
    (c : OpenPartialHomeomorph X (DolbeaultRealAtlas.RealModel n))
    (hc : letI := DolbeaultRealAtlas.charted b
      c ∈ atlas (DolbeaultRealAtlas.RealModel n) X)
    (x : X) (hx : x ∈ c.source) (hvalue : φ x = 0)
    (hderiv : fderiv ℝ (φ ∘ c.symm) (c x) = 0)
    (s : smoothSections b P p (fun i : Fin (n+1) ↦ evenDegree i) ee) :
    (sectionOperator b P g h p ee eo
      (scalarSection (b := b) P p ee (scalar_smoothOn b P hφ) s)).val x = 0 := by
  let hsm := scalar_smoothOn b P hφ
  let a : P.Inside ⊤ := ⟨fixedDisplay b P x, le_top⟩
  have ha : x ∈ a.val.base := fixedDisplay_mem b P x
  have hz : a.val.e x ∈ a.val.domain := a.val.to_domain ha
  have hv : φ (a.val.e.symm (a.val.e x)) = 0 := by
    simpa [a.val.e.left_inv (a.val.source ha)] using hvalue
  have hd : fderiv ℝ (hsm.read a).val (a.val.e x) = 0 := by
    rw [read_fderiv_eq P hsm a hz]
    exact display_derivative_zero b P hφ c hc x hx hderiv a ha
  let v := (formsEquivSmoothSections b P p _ ee).symm s
  let w : ∀ i : Fin (n+1), P.Form ⊤ p (evenDegree i) := fun i ↦ hsm.mul (v i)
  have hw (i : Fin (n+1)) :
      eval a.val x (DolFinite.finiteFormOperator g h p w i) = 0 := by
    by_cases hi : i.val + 1 < n+1
    · rw [finite_form_interior (b := b) P g h p w i hi, map_add]
      have hdbar := dbar_product_zero P hsm a hz hv hd (v i)
      have hdag := dagger_product_zero (b := b) P g h hsm a hz hv hd (v ⟨i.val+1,hi⟩)
      rw [eval_zero_of_column_zero P a x ha _ hdbar, zero_add]
      change eval a.val x (Hodge.dagger g h p (evenDegree i+1) (hsm.mul (v ⟨i.val+1,hi⟩))) = 0
      exact eval_zero_of_column_zero P a x ha _ hdag
    · have hilast : i.val = n := by omega
      rw [finite_form_last (b := b) P g h p w i hilast]
      exact eval_zero_of_column_zero P a x ha _ (dbar_product_zero P hsm a hz hv hd (v i))
  rw [sectionOperator_apply]
  change (formsEquivSmoothSections b P p _ eo
      (DolFinite.finiteFormOperator g h p ((formsEquivSmoothSections b P p _ ee).symm
        (formsEquivSmoothSections b P p _ ee w)))).val x = 0
  rw [(formsEquivSmoothSections b P p _ ee).symm_apply_apply]
  change eo.symm (fun i ↦ eval a.val x (DolFinite.finiteFormOperator g h p w i)) = 0
  have ht : (fun i ↦ eval a.val x (DolFinite.finiteFormOperator g h p w i)) = 0 := by
    funext i
    exact hw i
  rw [ht]
  change eo.symm (0 : ProductModel (n := n) (r := r) p (fun i : Fin (n+1) ↦ evenDegree i + 1)) = (0 : Fo)
  exact map_zero _

/-- The zero-jet conclusion applies to any smooth section with the
pointwise values of the scalar product. -/
theorem sectionOperator_zero_jet_of_values {φ : X → ℂ}
    (hφ : letI := DolbeaultRealAtlas.charted b
      ContMDiff 𝓘(ℝ,DolbeaultRealAtlas.RealModel n) 𝓘(ℝ,ℂ) ∞ φ)
    (c : OpenPartialHomeomorph X (DolbeaultRealAtlas.RealModel n))
    (hc : letI := DolbeaultRealAtlas.charted b
      c ∈ atlas (DolbeaultRealAtlas.RealModel n) X)
    (x : X) (hx : x ∈ c.source) (hvalue : φ x = 0)
    (hderiv : fderiv ℝ (φ ∘ c.symm) (c x) = 0)
    (s t : smoothSections b P p (fun i : Fin (n+1) ↦ evenDegree i) ee)
    (ht : ∀ y, t.val y = φ y • s.val y) :
    (sectionOperator b P g h p ee eo t).val x = 0 := by
  have he : t = scalarSection (b := b) P p ee (scalar_smoothOn b P hφ) s := by
    apply Subtype.ext
    funext y
    rw [ht y, scalarSection_apply]
  rw [he]
  exact sectionOperator_zero_jet (b := b) P g h p ee eo hφ c hc x hx hvalue hderiv s

end ComplexGeometry.DolFirstJet
