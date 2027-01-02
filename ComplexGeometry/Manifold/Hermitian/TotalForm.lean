module

public import ComplexGeometry.Manifold.Hermitian.InnerProduct
public import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.Fiber
public import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.TypeDecomposition
public import ComplexGeometry.Manifold.Hermitian.Del
public import ComplexGeometry.Manifold.Hermitian.ModelCoordinates
public import ComplexGeometry.Manifold.Hermitian.Pointwise

/-!
# Forms of a fixed total degree in coordinate displays

A smooth complex-valued form of degree `k` is the sum of its components of type `(p, q)`. Its
coordinates form an element of mixed type, which is determined by the values of the form.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.FormComparison
open ANNS.ChapterIII ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.Bidegree.WithFrame.Connection ANNS.ChapterIII.Bidegree.Frame
open ComplexGeometry.ANNSComparison TopologicalSpace HolBundle HolBundle.Presentation
open ExteriorAlgebra
open scoped Manifold ContDiff ComplexConjugate TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {p q k : ℕ}

local notation "𝐞" => modelCoordinates E
local notation "𝐧" => Module.finrank ℂ E

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

/-- The coordinates at a point of a form of mixed type, in the preferred chart. -/
def mixedPoint (v : (trivialData E M 𝐞).MixedForm ⊤) (x : M) : Alg 𝐧 :=
  evaluate (n := 𝐧) (pointDisplay 𝐞 x).domain (𝐞 (chartAt E x x))
    (v.val ⟨pointDisplay 𝐞 x, le_top⟩ 0)

/-- A form of mixed type is determined by its coordinates at the points. -/
theorem mixedPoint_ext {v w : (trivialData E M 𝐞).MixedForm ⊤}
    (h : ∀ x, mixedPoint v x = mixedPoint w x) : v = w := by
  refine Subtype.ext (funext fun a ↦ a.val.ext fun x hx i ↦ ?_)
  let b := pointDisplay 𝐞 x
  have hb : x ∈ b.base := mem_pointDisplay 𝐞 (mem_chart_source E x)
  let c := a.val.cut b.base
  have hc : c.base ≤ b.base := inf_le_right
  have key (v : (trivialData E M 𝐞).MixedForm ⊤) : a.val.atPoint x (v.val a) i =
      ∑ j, c.coefficient b i j x •
        back (Jacobian.hol (c.coords b) (c.e x)) (b.atPoint x (v.val ⟨b, le_top⟩) j) := by
    have h₁ := Presentation.mixed_change (trivialData E M 𝐞) v c a.val le_top a.property
      (a.val.cut_le b.base)
    have h₂ := Presentation.mixed_change (trivialData E M 𝐞) v c b le_top le_top hc
    refine (a.val.at_cut b.base ⟨hx, hb⟩ _ i).symm.trans ?_
    refine (congrArg (fun u ↦ c.atPoint x u i) (h₁.symm.trans h₂)).trans ?_
    exact Display.at_transform _ _ _ _ _ ⟨hx, hb⟩
  rw [key v, key w]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Subsingleton.elim j 0]
  exact congrArg (fun u ↦ c.coefficient b i 0 x • back (Jacobian.hol (c.coords b) (c.e x)) u) (h x)

theorem mixedPoint_add (v w : (trivialData E M 𝐞).MixedForm ⊤) (x : M) :
    mixedPoint (v + w) x = mixedPoint v x + mixedPoint w x := map_add _ _ _

theorem mixedPoint_smul (c : ℂ) (v : (trivialData E M 𝐞).MixedForm ⊤) (x : M) :
    mixedPoint (c • v) x = c • mixedPoint v x :=
  (evaluate (n := 𝐧) (pointDisplay 𝐞 x).domain (𝐞 (chartAt E x x))).map_smul c _

/-- The coordinates of a typed form. -/
theorem mixedPoint_mixedCoordinates (φ : typedForms E M p q) (x : M) :
    mixedPoint (HermitianMetric.mixedCoordinates p q φ) x =
      Form.point ((formEquiv 𝐞 p q).symm φ) (pointDisplay 𝐞 x) x 0 :=
  (Form.point_eq _ (pointDisplay 𝐞 x) le_top (mem_pointDisplay 𝐞 (mem_chart_source E x)) 0).symm

variable (E M p q) in
/-- The component of type `(p, q)` as a typed form. -/
def typedProjection : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (p + q) →ₗ[ℂ] typedForms E M p q :=
  ((J₀).typeProjection p q).codRestrict _ fun φ ↦ isOfType_typeProjection rfl φ

/-- The coordinates of the component of type `(p, q)` of a form of degree `k = p + q`. -/
def componentCoordinates (h : p + q = k) :
    TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k →ₗ[ℂ] (trivialData E M 𝐞).MixedForm ⊤ := by
  subst h
  exact HermitianMetric.mixedCoordinates p q ∘ₗ typedProjection E M p q

theorem mixedPoint_component (h : p + q = k) (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) (x : M) :
    mixedPoint (componentCoordinates h φ) x ∈ ⋀[ℂ]^k (Letters 𝐧) ∧ ∀ t : Fin k → E,
      realize (n := 𝐧) k (mixedPoint (componentCoordinates h φ) x) (𝐞 ∘ t) =
        ((J₀).typeProjection p q φ).val x t := by
  subst h
  let ψ := typedProjection E M p q φ
  have hp : mixedPoint (componentCoordinates rfl φ) x =
    Form.point ((formEquiv 𝐞 p q).symm ψ) (pointDisplay 𝐞 x) x 0 :=
      mixedPoint_mixedCoordinates ψ x
  have hx := mem_pointDisplay 𝐞 (mem_chart_source E x)
  rw [hp]
  refine ⟨mem_exteriorPower_of_type (Form.point_degree _ (pointDisplay 𝐞 x) hx trivial 0),
    fun t ↦ ?_⟩
  have h := congrFun (congrArg (fun φ : typedForms E M p q ↦ φ.val.val)
    ((formEquiv 𝐞 p q).apply_symm_apply ψ)) x
  exact DFunLike.congr_fun h t

variable (k) in
/-- The coordinates of a form of degree `k`, as a form of mixed type. -/
def totalCoordinates :
    TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k →ₗ[ℂ] (trivialData E M 𝐞).MixedForm ⊤ :=
  ∑ pq : Finset.antidiagonal k,
    componentCoordinates (Finset.mem_antidiagonal.mp pq.property)

/-- **The coordinates of a form of degree `k`** at a point are the element of the exterior algebra
whose alternating form is the value there. -/
theorem mixedPoint_total (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k) (x : M) :
    mixedPoint (totalCoordinates k φ) x ∈ ⋀[ℂ]^k (Letters 𝐧) ∧ ∀ t : Fin k → E,
      realize (n := 𝐧) k (mixedPoint (totalCoordinates k φ) x) (𝐞 ∘ t) = φ.val x t := by
  let P : (trivialData E M 𝐞).MixedForm ⊤ →ₗ[ℂ] Alg 𝐧 :=
    { toFun := fun v ↦ mixedPoint v x
      map_add' := fun v w ↦ mixedPoint_add v w x
      map_smul' := fun c v ↦ mixedPoint_smul c v x }
  have hP : mixedPoint (totalCoordinates k φ) x = ∑ pq : Finset.antidiagonal k,
      mixedPoint (componentCoordinates (Finset.mem_antidiagonal.mp pq.property) φ) x := by
    change P _ = _
    rw [totalCoordinates, LinearMap.sum_apply, map_sum]
    rfl
  rw [hP]
  refine ⟨Submodule.sum_mem _ fun pq _ ↦ (mixedPoint_component _ φ x).1, fun t ↦ ?_⟩
  rw [map_sum, sum_apply]
  rw [Finset.sum_congr rfl fun pq _ ↦ (mixedPoint_component _ φ x).2 t]
  have hs := congrArg (fun φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k ↦ φ.val x t)
    (sum_typeProjection φ)
  let ev : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k →+ ℂ :=
    { toFun := fun φ ↦ φ.val x t, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  refine Eq.trans ?_ hs
  refine Eq.trans ?_ (map_sum ev _ _).symm
  exact Finset.sum_coe_sort (Finset.antidiagonal k)
    (fun pq ↦ ((J₀).typeProjection pq.1 pq.2 φ).val x t)

theorem totalCoordinates_injective : Function.Injective (totalCoordinates (E := E) (M := M) k) := by
  intro φ ψ h
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun t ↦ ?_)
  exact ((mixedPoint_total φ x).2 t).symm.trans ((congrArg
    (fun v ↦ realize (n := 𝐧) k (mixedPoint v x) (𝐞 ∘ t)) h).trans ((mixedPoint_total ψ x).2 t))

end ComplexGeometry.FormComparison
