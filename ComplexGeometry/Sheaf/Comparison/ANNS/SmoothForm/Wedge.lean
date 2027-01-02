module

public import ANNS.ChapterIII.TensorBidegree
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.Global
import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.Fiber

/-!
# Products of forms in coordinate displays

The product of the exterior algebra of the letters is the wedge product of alternating forms. Hence
types add under the wedge product of smooth forms.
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
open ExteriorAlgebra Matrix
open scoped Manifold ContDiff TauCeti.ComplexManifold TensorProduct

variable {n k l : ℕ}

/-- The wedge product of complex-valued alternating forms on a real vector space, normalized by
`1 / (k! l!)`. On one-forms it is `(α ∧ β)(v, w) = α(v) β(w) - α(w) β(v)`. -/
abbrev complexWedge {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ : V [⋀^Fin k]→L[ℝ] ℂ) (ψ : V [⋀^Fin l]→L[ℝ] ℂ) : V [⋀^Fin (k + l)]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.mul ℝ ℂ).continuous₂ φ ψ

/-- The product of letters, before alternation. -/
def letterProduct (u : Fin k → Letters n) : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ H n) ℂ :=
  (MultilinearMap.mkPiAlgebra ℝ (Fin k) ℂ).compLinearMap fun i ↦ evalReal (u i)

/-- The form of a word is the alternation of the product of its letters. -/
theorem realize_letterProduct (u : Fin k → Letters n) :
    (realize k (ιMulti ℂ k u)).toAlternatingMap = (letterProduct u).alternatization := by
  refine AlternatingMap.ext fun v ↦ ?_
  change realize k (ιMulti ℂ k u) v = _
  rw [realize_apply, evaluate_det, Matrix.det_apply, MultilinearMap.alternatization_apply]
  rfl

/-- The product of two words. -/
theorem realize_word_mul (u : Fin k → Letters n) (u' : Fin l → Letters n) :
    realize (k + l) (ιMulti ℂ k u * ιMulti ℂ l u') =
      complexWedge (realize k (ιMulti ℂ k u)) (realize l (ιMulti ℂ l u')) := by
  refine ContinuousAlternatingMap.toAlternatingMap_injective ?_
  rw [ιMulti_mul_ιMulti, realize_letterProduct,
    ContinuousAlternatingMap.pairedWedge_toAlternatingMap_of_eq_alternatization _ _
      (realize_letterProduct u) (realize_letterProduct u')]
  refine congrArg _ (MultilinearMap.ext fun v ↦ ?_)
  refine (Fin.prod_univ_add _).trans ?_
  simp only [Fin.append_left, Fin.append_right]
  rw [LinearMap.compMultilinearMap_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, ContinuousAlternatingMap.pairingLinear_tmul]
  rfl

section Linear

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (k l V) in
/-- The wedge product of complex-valued alternating forms as a bilinear map. -/
def complexWedgeₗ : (V [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] (V [⋀^Fin l]→L[ℝ] ℂ) →ₗ[ℂ]
    (V [⋀^Fin (k + l)]→L[ℝ] ℂ) :=
  LinearMap.mk₂ ℂ complexWedge
    (fun _ _ _ ↦ ContinuousAlternatingMap.pairedWedge_add_left _ _ _ _ _)
    (fun c φ ψ ↦ ContinuousAlternatingMap.pairedWedge_smul_left_of_map_smul _ _ (c := c) (d := c)
      (fun a b ↦ smul_mul_assoc c a b) φ ψ)
    (fun _ _ _ ↦ ContinuousAlternatingMap.pairedWedge_add_right _ _ _ _ _)
    (fun c φ ψ ↦ ContinuousAlternatingMap.pairedWedge_smul_right_of_map_smul _ _ (c := c) (d := c)
      (fun a b ↦ mul_smul_comm c a b) φ ψ)

end Linear

/-- **The product of homogeneous elements is the wedge product of their forms.** -/
theorem realize_mul {a b : Alg n} (ha : a ∈ ⋀[ℂ]^k (Letters n)) (hb : b ∈ ⋀[ℂ]^l (Letters n)) :
    realize (k + l) (a * b) = complexWedge (realize k a) (realize l b) := by
  rw [← ιMulti_span_fixedDegree] at ha hb
  refine Submodule.span_induction₂ (p := fun a b _ _ ↦
    realize (k + l) (a * b) = complexWedgeₗ k l (H n) (realize k a) (realize l b))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
  · rintro _ _ ⟨u, rfl⟩ ⟨u', rfl⟩
    exact realize_word_mul u u'
  · intros
    simp only [zero_mul, map_zero, LinearMap.zero_apply]
  · intros
    simp only [mul_zero, map_zero]
  · intro _ _ _ _ _ _ h h'
    simp only [add_mul, map_add, LinearMap.add_apply, h, h']
  · intro _ _ _ _ _ _ h h'
    simp only [mul_add, map_add, h, h']
  · intro _ _ _ _ _ h
    simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply, h]
  · intro _ _ _ _ _ h
    simp only [mul_smul_comm, map_smul, h]

/-- The types of two elements add under the product. -/
theorem ofType_mul {p q p' q' : ℕ} {a b : Alg n} (ha : ofType p q a) (hb : ofType p' q' b) :
    ofType (p + p') (q + q') (a * b) := by
  refine type_induction (fun a ↦ ofType (p + p') (q + q') (a * b)) (fun J K ↦ ?_)
    (by rw [zero_mul]; exact type_zero) (fun x y hx hy ↦ by rw [add_mul]; exact type_add hx hy)
    (fun c x hx ↦ by rw [smul_mul_assoc]; exact type_smul c hx) ha
  refine type_induction (fun b ↦ ofType (p + p') (q + q') (blade (code J K) * b)) (fun J' K' ↦ ?_)
    (by rw [mul_zero]; exact type_zero) (fun x y hx hy ↦ by rw [mul_add]; exact type_add hx hy)
    (fun c x hx ↦ by rw [mul_smul_comm]; exact type_smul c hx) hb
  rw [blade, blade, ← monomial_basis, ← monomial_basis]
  exact monomial_mul J K J' K'

theorem realize_cast (h : k = l) (w : Alg n) (v : Fin l → H n) :
    realize l w v = realize k w (v ∘ Fin.cast h) := by
  subst h
  rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  (e : E ≃L[ℂ] (Fin n → ℂ)) {U : Opens M} {p q p' q' : ℕ}

omit [FiniteDimensional ℂ E] in
/-- The wedge product of the forms on a tangent space given by two homogeneous elements. -/
theorem complexWedge_comp {a b : Alg n} (ha : a ∈ ⋀[ℂ]^k (Letters n))
    (hb : b ∈ ⋀[ℂ]^l (Letters n)) :
    complexWedge ((realize k a).compContinuousLinearMap (e.toContinuousLinearMap.restrictScalars ℝ))
        ((realize l b).compContinuousLinearMap (e.toContinuousLinearMap.restrictScalars ℝ)) =
      (realize (k + l) (a * b)).compContinuousLinearMap
        (e.toContinuousLinearMap.restrictScalars ℝ) := by
  rw [realize_mul ha hb]
  refine ContinuousAlternatingMap.ext fun t ↦ ?_
  change _ = complexWedge (realize k a) (realize l b) (e ∘ t)
  rw [ContinuousAlternatingMap.pairedWedge_apply, ContinuousAlternatingMap.pairedWedge_apply]
  rfl

/-- If the coordinates of a form at a point are the product of the coordinates of two forms, then
its value there is the wedge product of their values. Only the total degrees are assumed to agree,
because products of forms in coordinate displays are not all indexed by literal sums. -/
theorem value_mul {a b : ℕ} (v : (trivialData E M e).Form U p q)
    (w : (trivialData E M e).Form U p' q') (u : (trivialData E M e).Form U a b)
    (hk : p + q + (p' + q') = a + b) {x : M} (hx : x ∈ U)
    (h : (Form.point u (pointDisplay e x) x 0 : Alg n) =
      (Form.point v (pointDisplay e x) x 0 : Alg n) * Form.point w (pointDisplay e x) x 0)
    (t : Fin (a + b) → E) :
    value e u x t = complexWedge (value e v x) (value e w x) (t ∘ Fin.cast hk) := by
  have hv := mem_exteriorPower_of_type
    (Form.point_degree v (pointDisplay e x) (mem_pointDisplay e (mem_chart_source E x)) hx 0)
  have hw := mem_exteriorPower_of_type
    (Form.point_degree w (pointDisplay e x) (mem_pointDisplay e (mem_chart_source E x)) hx 0)
  change realize (n := n) (a + b) (Form.point u (pointDisplay e x) x 0) (e ∘ t) = _
  rw [h, realize_cast hk]
  exact (DFunLike.congr_fun (complexWedge_comp e hv hw) _).symm

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

/-- **The types of two smooth forms add under the wedge product.** -/
theorem isOfType_wedgeWith {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k}
    {ψ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ l} (hφ : φ.IsOfType J₀ p q) (hψ : ψ.IsOfType J₀ p' q') :
    (TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) φ ψ).IsOfType J₀
      (p + p') (q + q') := by
  obtain rfl := hφ.add_eq
  obtain rfl := hψ.add_eq
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨v, rfl⟩ := exists_toSmoothForm_eq e hφ
  obtain ⟨w, rfl⟩ := exists_toSmoothForm_eq e hψ
  refine TauCeti.SmoothForm.isOfType_iff_forall.mpr ⟨by omega, fun x ↦ ?_⟩
  have hv := Form.point_degree v (pointDisplay e x) (mem_pointDisplay e (mem_chart_source E x))
    trivial 0
  have hw := Form.point_degree w (pointDisplay e x) (mem_pointDisplay e (mem_chart_source E x))
    trivial 0
  rw [TauCeti.SmoothForm.coe_wedgeWith, TauCeti.RoughForm.wedgeWith_apply']
  have h := complexWedge_comp e (mem_exteriorPower_of_type hv) (mem_exteriorPower_of_type hw)
  have ht := isOfType_comp e (k := p + q + (p' + q')) (by omega) (ofType_mul hv hw) x
  rw [← h] at ht
  exact ht

end ComplexGeometry.FormComparison
