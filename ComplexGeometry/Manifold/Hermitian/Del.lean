module

public import ComplexGeometry.Manifold.Hermitian.Decomposition
import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.Differential
import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.Wedge

/-!
# The operator `∂` in coordinate displays

For the trivial line bundle with its constant metric the Chern connection has no connection form,
and its part of type `(1, 0)` is the operator `∂` on smooth forms.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.HermitianMetric
open ANNS.ChapterIII ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.Bidegree.WithFrame.Connection ANNS.ChapterIII.Bidegree.Frame
open ComplexGeometry.ANNSComparison TopologicalSpace HolBundle HolBundle.Presentation
open FormComparison
open scoped Manifold ContDiff ComplexConjugate TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {p q : ℕ}

local notation "𝐞" => modelCoordinates E
local notation "𝐧" => Module.finrank ℂ E

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

/-- In the constant frame the matrix of the constant metric is the identity. -/
theorem constantMetric_M (x : M) : (constantMetric E M).M (pointDisplay 𝐞 x) = 1 := by
  refine Matrix.ext fun i j ↦ scalar_ext fun z hz ↦ ?_
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  let a := pointDisplay 𝐞 x
  have hb (y : M) : a.basisVector y 0 = (Pi.single 0 1 : H 1) :=
    (localFrame_read y _).symm.trans
      (((trivialData E M 𝐞).localFrame ()).read_write (Set.mem_univ y) _)
  refine ((constantMetric E M).gram_apply a ⟨z, hz⟩ 0 0).trans ?_
  rw [hb]
  change (Pi.single 0 1 : H 1) 0 * conj ((Pi.single 0 1 : H 1) 0) = _
  rw [Matrix.one_apply_eq]
  refine Eq.trans ?_ (one_value hz).symm
  simp

omit [FiniteDimensional ℂ E] in
theorem onForms_one {D : Opens (H 𝐧)} : onForms D .hol (scalar D 1) = 0 := by
  have h (i : Fin 𝐧) : partialOp (direction D) .hol i (1 : Scalar D) = 0 := by
    refine scalar_ext fun z hz ↦ ?_
    have h₁ (u : H 𝐧) : (dirValue D u (1 : Scalar D)).val z = 0 := by
      rw [dirValue_eq _ _ hz]
      have he : (1 : Scalar D).val =ᶠ[nhds z] fun _ ↦ 1 := by
        filter_upwards [D.isOpen.eventually_mem hz] with y hy
        exact one_value hy
      rw [he.fderiv_eq]
      simp
    change (1 / 2 : ℂ) * ((dirValue D (OneOne.e i) (1 : Scalar D)).val z +
      -Complex.I * (dirValue D (Complex.I • OneOne.e i) (1 : Scalar D)).val z) = 0
    rw [h₁, h₁]
    ring
  rw [scalar_eq, onForms, derivative, derive_simple]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [h, TensorProduct.zero_tmul]

/-- The connection form of the constant metric vanishes in the constant frame. -/
theorem constantMetric_Γ (x : M) : (constantMetric E M).Γ (pointDisplay 𝐞 x) = 0 := by
  rw [Metric.Γ, constantMetric_M, chern]
  have h : opMatrix .hol (includeM (pointDisplay 𝐞 x).domain 1 1) = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    exact onForms_one
  rw [h, Matrix.mul_zero]

/-- **The operator `∂`** on forms in coordinate displays is that of smooth forms. -/
theorem del_eq_partialH (v : (trivialData E M 𝐞).Form ⊤ p q) (x : M)
    (t : Fin (p + q + 1) → E) : ((J₀).del (toSmoothForm 𝐞 v)).val x t =
      value 𝐞 ((constantMetric E M).partialH ⊤ p q v) x (t ∘ Fin.cast (by omega)) := by
  have hx := mem_pointDisplay 𝐞 (mem_chart_source E x)
  have h₀ : holOp ((constantMetric E M).Γ (pointDisplay 𝐞 x))
      (v.val ⟨pointDisplay 𝐞 x, le_top⟩) 0 =
        onForms (pointDisplay 𝐞 x).domain .hol (coordinateForm 𝐞 v x) := by
    rw [constantMetric_Γ, holOp_apply, Matrix.zero_mulVec, add_zero]
    rfl
  have hp : Form.point ((constantMetric E M).partialH ⊤ p q v) (pointDisplay 𝐞 x) x 0 =
      evaluate (n := 𝐧) (pointDisplay 𝐞 x).domain (𝐞 (chartAt E x x))
        (onForms (pointDisplay 𝐞 x).domain .hol (coordinateForm 𝐞 v x)) := by
    refine (Form.point_eq _ (pointDisplay 𝐞 x) le_top hx 0).trans ?_
    exact congrArg (evaluate (n := 𝐧) (pointDisplay 𝐞 x).domain (𝐞 (chartAt E x x))) h₀
  refine (DFunLike.congr_fun (del_toSmoothForm 𝐞 v x) t).trans ?_
  change realize (n := 𝐧) (p + q + 1) _ (𝐞 ∘ t) = realize (n := 𝐧) (p + 1 + q) _ _
  rw [hp, realize_cast (show p + q + 1 = p + 1 + q by omega)]
  rfl

end ComplexGeometry.HermitianMetric
