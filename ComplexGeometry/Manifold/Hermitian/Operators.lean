module

public import ComplexGeometry.Manifold.Hermitian.TotalForm

/-!
# The operators of Hermitian geometry in coordinate displays

On smooth forms of degree `k` the product with the fundamental form, `∂̄` and `∂` correspond to the
operators of the vendored theory on coordinates of mixed type.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.HermitianMetric
open ANNS.ChapterIII ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.Bidegree.WithFrame.Connection ANNS.ChapterIII.Bidegree.Frame
open ANNS.ChapterIII.Bidegree.FiberHodge
open ComplexGeometry.ANNSComparison TopologicalSpace HolBundle HolBundle.Presentation
open ExteriorAlgebra FormComparison
open scoped Manifold ContDiff ComplexConjugate TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (g : HermitianMetric E M) {p q k : ℕ}

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

omit [FiniteDimensional ℂ E] in
/-- Homogeneous elements with the same alternating form are equal. -/
theorem _root_.ComplexGeometry.FormComparison.realize_injective {a b : Alg n}
    (ha : a ∈ ⋀[ℂ]^k (Letters n)) (hb : b ∈ ⋀[ℂ]^k (Letters n))
    (h : ∀ t : Fin k → E, realize (n := n) k a (e ∘ t) = realize (n := n) k b (e ∘ t)) : a = b := by
  rw [← encode_realize ha, ← encode_realize hb]
  refine congrArg encode (ContinuousAlternatingMap.ext fun t ↦ ?_)
  have ht : e ∘ (e.symm ∘ t) = t := funext fun i ↦ e.apply_symm_apply (t i)
  rw [← ht]
  exact h _

/-- A form of mixed type with the values of a form of degree `k` is its coordinate expression. -/
theorem eq_totalCoordinates {v : (trivialData E M e).MixedForm ⊤}
    {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k}
    (h : ∀ x, mixedPoint e v x ∈ ⋀[ℂ]^k (Letters n) ∧ ∀ t : Fin k → E,
      realize (n := n) k (mixedPoint e v x) (e ∘ t) = φ.val x t) : v = totalCoordinates e k φ :=
  mixedPoint_ext e fun x ↦ realize_injective e (h x).1 (mixedPoint_total e φ x).1 fun t ↦
    ((h x).2 t).trans ((mixedPoint_total e φ x).2 t).symm

/-- A symbol acts on the coordinates at a point by the matrix of the metric there. -/
theorem mixedPoint_symbol (F : Natural) (v : (trivialData E M e).MixedForm ⊤) (x : M) :
    mixedPoint e (symbol (g.toFundamental e) F (trivialData E M e) ⊤ v) x =
      F.act ((g.toFundamental e).val x) (mixedPoint e v x) := by
  have hx := mem_pointDisplay e (mem_chart_source E x)
  let a := pointDisplay e x
  have hm : (a.baseMetric (g.toFundamental e)).m (a.e x) = (g.toFundamental e).val x := by
    change baseEntries (g.toFundamental e) ((pure E M e).coord x) _ = _
    rw [baseEntries_eq]
    exact (pure E M e).matrix_self _ x
  refine (F.local_apply (a.baseMetric (g.toFundamental e)) _ (a.to_domain hx)).trans ?_
  rw [hm]
  rfl

/-- **The product with the fundamental form in coordinates.** -/
theorem totalCoordinates_wedge (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    totalCoordinates e (2 + k) (TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
        g.complexFundamentalForm φ) =
      Hodge.wedgeE (g.toFundamental e) (trivialData E M e) ⊤ (totalCoordinates e k φ) := by
  refine (eq_totalCoordinates e fun x ↦ ?_).symm
  obtain ⟨hw, hφ⟩ := mixedPoint_total e φ x
  let a := (g.toFundamental e).val x
  have hω := mem_exteriorPower_of_type (Lefschetz.ppForm_type a)
  have hp : mixedPoint e (Hodge.wedgeE (g.toFundamental e) (trivialData E M e) ⊤
      (totalCoordinates e k φ)) x =
        ppForm OneOne.singleRow a * mixedPoint e (totalCoordinates e k φ) x :=
    g.mixedPoint_symbol e Natural.up _ x
  rw [hp]
  refine ⟨?_, fun t ↦ ?_⟩
  · have h := SetLike.mul_mem_graded (A := fun i : ℕ ↦ ⋀[ℂ]^i (Letters n)) hω hw
    exact h
  · rw [realize_mul hω hw]
    have h₁ (t : Fin 2 → E) : realize (n := n) 2 (ppForm OneOne.singleRow a) (e ∘ t) =
        g.complexFundamentalForm.val x t := by
      rw [show ppForm OneOne.singleRow a = g.pointForm e x from g.ppForm_toFundamental e x]
      exact DFunLike.congr_fun (g.value_displayFundamentalForm e x) t
    rw [TauCeti.SmoothForm.coe_wedgeWith, TauCeti.RoughForm.wedgeWith_apply',
      ContinuousAlternatingMap.pairedWedge_apply, ContinuousAlternatingMap.pairedWedge_apply]
    refine congrArg _ (Finset.sum_congr rfl fun σ _ ↦ congrArg _
      (congrArg₂ (fun a b ↦ ContinuousLinearMap.mul ℝ ℂ a b) ?_ ?_))
    · exact h₁ _
    · exact hφ _

/-- The coordinates of a typed form are its coordinates as a form of total degree. -/
theorem totalCoordinates_typed (φ : typedForms E M p q) :
    totalCoordinates e (p + q) φ.val = mixedCoordinates e p q φ := by
  refine (eq_totalCoordinates e fun x ↦ ?_).symm
  rw [mixedPoint_mixedCoordinates]
  refine ⟨mem_exteriorPower_of_type (Form.point_degree _ (pointDisplay e x)
    (mem_pointDisplay e (mem_chart_source E x)) trivial 0), fun t ↦ ?_⟩
  exact DFunLike.congr_fun (congrFun (congrArg (fun φ : typedForms E M p q ↦ φ.val.val)
    ((formEquiv e p q).apply_symm_apply φ)) x) t

/-- Two linear maps on forms of degree `k` which agree on typed forms are equal. -/
theorem _root_.ComplexGeometry.FormComparison.linearMap_ext_typed {V : Type} [AddCommGroup V]
    [Module ℂ V] {f f' : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k →ₗ[ℂ] V}
    (h : ∀ p q φ, φ.IsOfType J₀ p q → f φ = f' φ) : f = f' := by
  refine LinearMap.ext fun φ ↦ ?_
  rw [← sum_typeProjection φ, map_sum, map_sum]
  exact Finset.sum_congr rfl fun pq hpq ↦
    h _ _ _ (isOfType_typeProjection (Finset.mem_antidiagonal.mp hpq) φ)

/-- **The operator `∂̄` in coordinates.** -/
theorem totalCoordinates_delBar (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    totalCoordinates e (k + 1) ((J₀).delBar φ) =
      Hodge.anti (trivialData E M e) ⊤ (totalCoordinates e k φ) := by
  refine LinearMap.congr_fun (linearMap_ext_typed
    (f := totalCoordinates e (k + 1) ∘ₗ (J₀).delBar)
    (f' := Hodge.anti (trivialData E M e) ⊤ ∘ₗ totalCoordinates e k) fun p q φ hφ ↦ ?_) φ
  obtain rfl := hφ.add_eq
  let ψ : typedForms E M p q := ⟨φ, hφ⟩
  refine (totalCoordinates_typed e (typedDelBar E M p q ψ)).trans ?_
  change _ = Hodge.anti (trivialData E M e) ⊤ (totalCoordinates e (p + q) ψ.val)
  rw [totalCoordinates_typed]
  change (trivialData E M e).asMixed ⊤ p (q + 1) _ = _
  exact congrArg ((trivialData E M e).asMixed ⊤ p (q + 1)) (formEquiv_symm_typedDelBar e ψ)

theorem totalCoordinates_del_typed (φ : typedForms E M p q) :
    totalCoordinates e (p + q + 1) ((J₀).del φ.val) =
      Hodge.hol (constantMetric E M e) ⊤ (mixedCoordinates e p q φ) := by
  let v := (formEquiv e p q).symm φ
  let w := (constantMetric E M e).partialH ⊤ p q v
  have hv : toSmoothForm e v = φ.val :=
    congrArg Subtype.val ((formEquiv e p q).apply_symm_apply φ)
  have hw : Hodge.hol (constantMetric E M e) ⊤ (mixedCoordinates e p q φ) =
      (trivialData E M e).asMixed ⊤ (p + 1) q w := Hodge.hol_typed (constantMetric E M e) v
  rw [hw]
  refine (eq_totalCoordinates e fun x ↦ ?_).symm
  have hx := mem_pointDisplay e (mem_chart_source E x)
  have hp : mixedPoint e ((trivialData E M e).asMixed ⊤ (p + 1) q w) x =
      Form.point w (pointDisplay e x) x 0 := (Form.point_eq w (pointDisplay e x) le_top hx 0).symm
  rw [hp]
  have hd : p + 1 + q = p + q + 1 := by omega
  refine ⟨hd ▸ mem_exteriorPower_of_type (Form.point_degree w (pointDisplay e x) hx trivial 0),
    fun t ↦ ?_⟩
  have h := del_eq_partialH e v x t
  rw [hv] at h
  refine Eq.trans ?_ h.symm
  exact realize_cast hd _ (e ∘ t)

/-- **The operator `∂` in coordinates.** -/
theorem totalCoordinates_del (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) :
    totalCoordinates e (k + 1) ((J₀).del φ) =
      Hodge.hol (constantMetric E M e) ⊤ (totalCoordinates e k φ) := by
  refine LinearMap.congr_fun (linearMap_ext_typed
    (f := totalCoordinates e (k + 1) ∘ₗ (J₀).del)
    (f' := Hodge.hol (constantMetric E M e) ⊤ ∘ₗ totalCoordinates e k) fun p q φ hφ ↦ ?_) φ
  obtain rfl := hφ.add_eq
  change totalCoordinates e (p + q + 1) ((J₀).del φ) =
    Hodge.hol (constantMetric E M e) ⊤ (totalCoordinates e (p + q) φ)
  rw [show totalCoordinates e (p + q) φ = _ from totalCoordinates_typed e ⟨φ, hφ⟩]
  exact totalCoordinates_del_typed e ⟨φ, hφ⟩

end ComplexGeometry.HermitianMetric
