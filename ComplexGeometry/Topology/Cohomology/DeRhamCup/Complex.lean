module

import ComplexGeometry.Topology.Cohomology.DeRhamCup.Comparison
public import ComplexGeometry.Manifold.OneForm.Cohomology.ComplexDeRham
import ComplexGeometry.Topology.Cohomology.Linear.CupValues
public import ComplexGeometry.Topology.Cohomology.Real.IntegralValues
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.Geometry.Manifold.SmoothSingular.SingularCohomology

/-!
# The complex de Rham homomorphism is multiplicative

Complex-valued closed forms have classes in the singular cohomology with values in `ℂ` of the real
chains. The exterior product of complex-valued forms goes to the cup product for the
multiplication of `ℂ`.
-/

@[expose] public section
noncomputable section
namespace ComplexGeometry.Singular
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti HomologicalComplex
open scoped Manifold ContDiff TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The coefficient map sending `1` to a complex number. -/
def complexCoefficient (z : ℂ) : ModuleCat.of ℝ ℝ ⟶ ModuleCat.of ℝ ℂ :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ ℂ z)

/-- Multiplication of complex cochain values. -/
def complexMultiplication : ModuleCat.of ℝ ℂ ⊗ ModuleCat.of ℝ ℂ ⟶ ModuleCat.of ℝ ℂ :=
  ModuleCat.ofHom (LinearMap.mul' ℝ ℂ)

private theorem complexCoefficient_tensor (z w : ℂ) :
    (complexCoefficient z ⊗ₘ complexCoefficient w) ≫ complexMultiplication =
      (λ_ (ModuleCat.of ℝ ℝ)).hom ≫ complexCoefficient (z * w) := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
  change (a • z) * (b • w) = (a • b) • (z * w)
  rw [smul_mul_smul_comm, smul_eq_mul]

variable (X : Type) [TopologicalSpace X]

/-- Singular cohomology with values in `ℂ` of the real singular chains. -/
abbrev ComplexValuedCohomology (n : ℕ) :=
  (TopCat.of X).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℂ) n

/-- The class with values in `ℂ` obtained from a real class by multiplication with `z`. -/
def toComplexValues (n : ℕ) (z : ℂ) :
    RealCohomology X n →ₗ[ℝ]
      ComplexValuedCohomology X n :=
  ((TopCat.of X).singularCohomologyValueMap ℝ (complexCoefficient z) n).hom

/-- The cup product of classes with values in `ℂ`. -/
def complexCup (k l : ℕ) :
    ComplexValuedCohomology X k →ₗ[ℝ] ComplexValuedCohomology X l →ₗ[ℝ]
      ComplexValuedCohomology X (k + l) :=
  (TopCat.of X).singularCup ℝ (λ_ (ModuleCat.of ℝ ℝ)).inv complexMultiplication k l (k + l) rfl

private theorem toComplexValues_add (n : ℕ) (z w : ℂ)
    (a : RealCohomology X n) :
    toComplexValues X n (z + w) a = toComplexValues X n z a + toComplexValues X n w a := by
  have hc : complexCoefficient (z + w) = complexCoefficient z + complexCoefficient w := by
    ext
    simp [complexCoefficient]
  let K := (TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℝ ℝ)
  have h : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℝ ℝ)).linearYonedaObjMap ℝ
      (complexCoefficient (z + w)) =
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℝ ℝ)).linearYonedaObjMap ℝ
        (complexCoefficient z) +
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℝ ℝ)).linearYonedaObjMap ℝ
        (complexCoefficient w) := by
    ext i (u : _ ⟶ _)
    refine (ChainComplex.linearYonedaObjMap_f_hom_apply ℝ K _ i u).trans ?_
    refine ((congrArg (u ≫ ·) hc).trans (Preadditive.comp_add _ _ _ u _ _)).trans ?_
    exact (congrArg₂ (· + ·) (ChainComplex.linearYonedaObjMap_f_hom_apply ℝ K _ i u)
      (ChainComplex.linearYonedaObjMap_f_hom_apply ℝ K _ i u)).symm
  exact ConcreteCategory.congr_hom ((congrArg (homologyMap · n) h).trans (homologyMap_add _ _ n)) a

private theorem toComplexValues_neg (n : ℕ) (z : ℂ)
    (a : RealCohomology X n) :
    toComplexValues X n (-z) a = -toComplexValues X n z a := by
  have h0 := toComplexValues_add X n 0 0 a
  have h := toComplexValues_add X n (-z) z a
  rw [neg_add_cancel] at h
  rw [add_zero, left_eq_add] at h0
  exact eq_neg_of_add_eq_zero_left (h.symm.trans h0)

/-- The cup product of two real classes with complex factors. -/
theorem complexCup_toComplexValues (k l : ℕ) (z w : ℂ)
    (a : RealCohomology X k)
    (b : RealCohomology X l) :
    complexCup X k l (toComplexValues X k z a) (toComplexValues X l w b) =
      toComplexValues X (k + l) (z * w) ((TopCat.of X).singularCup ℝ (λ_ (ModuleCat.of ℝ ℝ)).inv
        (λ_ (ModuleCat.of ℝ ℝ)).hom k l (k + l) rfl a b) := by
  simp only [complexCup, TauCeti.singularCup_def]
  exact cup_change_values (k := ℝ) ((TopCat.of X).alexanderWhitneyDiagonal
    (λ_ (ModuleCat.of ℝ ℝ)).inv) (λ_ (ModuleCat.of ℝ ℝ)).hom complexMultiplication
    (complexCoefficient z) (complexCoefficient w) (complexCoefficient (z * w))
    (complexCoefficient_tensor z w) k l (k + l) rfl a b

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The real part of an exterior product. -/
theorem re_wedgeWith_mul {k l : ℕ} (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ l) :
    SmoothForm.mapCoeff Complex.reCLM (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) φ ψ) =
      SmoothForm.wedge (SmoothForm.mapCoeff Complex.reCLM φ) (SmoothForm.mapCoeff Complex.reCLM ψ) -
        SmoothForm.wedge (SmoothForm.mapCoeff Complex.imCLM φ)
          (SmoothForm.mapCoeff Complex.imCLM ψ) := by
  apply Subtype.ext
  funext x
  ext v
  rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  change Complex.re ((SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) φ ψ).val x v) =
    (SmoothForm.wedge _ _).val x v - (SmoothForm.wedge _ _).val x v
  simp only [SmoothForm.coe_wedgeWith, SmoothForm.coe_wedge, RoughForm.wedgeWith_apply,
    RoughForm.wedge_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  rw [← smul_sub, ← Finset.sum_sub_distrib, Complex.smul_re, Complex.re_sum]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ ↦ ?_)
  rw [← smul_sub]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Units.smul_def]

/-- The imaginary part of an exterior product. -/
theorem im_wedgeWith_mul {k l : ℕ} (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ l) :
    SmoothForm.mapCoeff Complex.imCLM (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) φ ψ) =
      SmoothForm.wedge (SmoothForm.mapCoeff Complex.reCLM φ) (SmoothForm.mapCoeff Complex.imCLM ψ) +
        SmoothForm.wedge (SmoothForm.mapCoeff Complex.imCLM φ)
          (SmoothForm.mapCoeff Complex.reCLM ψ) := by
  apply Subtype.ext
  funext x
  ext v
  rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  change Complex.im ((SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) φ ψ).val x v) =
    (SmoothForm.wedge _ _).val x v + (SmoothForm.wedge _ _).val x v
  simp only [SmoothForm.coe_wedgeWith, SmoothForm.coe_wedge, RoughForm.wedgeWith_apply,
    RoughForm.wedge_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  rw [← smul_add, ← Finset.sum_add_distrib, Complex.smul_im, Complex.im_sum]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ ↦ ?_)
  rw [← smul_add]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Units.smul_def]
  ring

/-- The exterior product of two closed complex-valued forms. -/
def complexClosedWedge {k l : ℕ} (φ : complexClosedForms E M k) (ψ : complexClosedForms E M l) :
    complexClosedForms E M (k + l) :=
  ⟨SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) φ.val ψ.val, by
    change mextDerivₗ 𝓘(ℝ, E) (k + l) _ = 0
    have h {m : ℕ} (L : ℂ →L[ℝ] ℝ) (θ : complexClosedForms E M m) :
      SmoothForm.mapCoeff L θ.val ∈ closedForms 𝓘(ℝ, E) M m := (complexClosedCoeff L θ).property
    rw [← complexFormOfParts_re_im (SmoothForm.wedgeWith _ φ.val ψ.val),
      mextDeriv_complexFormOfParts, re_wedgeWith_mul, im_wedgeWith_mul,
      (mem_closedForms_iff_mextDerivₗ_eq_zero _ _).mp (sub_mem (SmoothForm.wedge_mem_closedForms
        (h _ φ) (h _ ψ)) (SmoothForm.wedge_mem_closedForms (h _ φ) (h _ ψ))),
      (mem_closedForms_iff_mextDerivₗ_eq_zero _ _).mp (add_mem (SmoothForm.wedge_mem_closedForms
        (h _ φ) (h _ ψ)) (SmoothForm.wedge_mem_closedForms (h _ φ) (h _ ψ)))]
    exact map_zero _⟩

/-- The exterior product is complex linear in the first form. -/
theorem complexClosedWedge_smul_left {k l : ℕ} (z : ℂ) (φ : complexClosedForms E M k)
    (ψ : complexClosedForms E M l) :
    complexClosedWedge (z • φ) ψ = z • complexClosedWedge φ ψ := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  ext v
  change (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) (z • φ.val) ψ.val).val x v =
    z • (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) φ.val ψ.val).val x v
  rw [SmoothForm.coe_wedgeWith, SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply,
    RoughForm.wedgeWith_apply]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [smul_comm z, smul_comm z]
  exact congrArg _ (congrArg _ (smul_mul_assoc z _ _))

/-- The exterior product is complex linear in the second form. -/
theorem complexClosedWedge_smul_right {k l : ℕ} (z : ℂ) (φ : complexClosedForms E M k)
    (ψ : complexClosedForms E M l) :
    complexClosedWedge φ (z • ψ) = z • complexClosedWedge φ ψ := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  ext v
  change (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) φ.val (z • ψ.val)).val x v =
    z • (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) φ.val ψ.val).val x v
  rw [SmoothForm.coe_wedgeWith, SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply,
    RoughForm.wedgeWith_apply]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [smul_comm z, smul_comm z]
  exact congrArg _ (congrArg _ (mul_smul_comm z _ _))

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

variable (E M) in
/-- The de Rham homomorphism on complex-valued forms, by real and imaginary parts. -/
def complexDeRhamHom (k : ℕ) : ComplexDeRham E M k →ₗ[ℝ] ComplexValuedCohomology M k :=
  ((toComplexValues M k 1 ∘ₗ deRhamHom 𝓘(ℝ, E) M k).coprod
    (toComplexValues M k Complex.I ∘ₗ deRhamHom 𝓘(ℝ, E) M k)) ∘ₗ
      (complexDeRhamParts E M k).toLinearMap

theorem complexDeRhamHom_mk {k : ℕ} (φ : complexClosedForms E M k) :
    complexDeRhamHom E M k (Submodule.Quotient.mk φ) =
      toComplexValues M k 1 (deRhamHom 𝓘(ℝ, E) M k
        (deRhamCohomology.mk 𝓘(ℝ, E) k (complexClosedCoeff Complex.reCLM φ))) +
      toComplexValues M k Complex.I (deRhamHom 𝓘(ℝ, E) M k
        (deRhamCohomology.mk 𝓘(ℝ, E) k (complexClosedCoeff Complex.imCLM φ))) := rfl

/-- The value on a homology class of real chains. The two real values are the integrals of the real
and the imaginary part of the form, by `singularKronecker_deRhamHom_mk_apply`. -/
theorem singularKronecker_complexDeRhamHom_mk {k : ℕ} (φ : complexClosedForms E M k)
    (c : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj
      (ModuleCat.of ℝ ℝ)).obj (TopCat.of M)) :
    ((TopCat.of M).singularKronecker ℝ k
        (complexDeRhamHom E M k (Submodule.Quotient.mk φ))).hom c =
      (((TopCat.of M).singularKronecker ℝ k (deRhamHom 𝓘(ℝ, E) M k
        (deRhamCohomology.mk 𝓘(ℝ, E) k (complexClosedCoeff Complex.reCLM φ)))).hom c : ℝ) +
      (((TopCat.of M).singularKronecker ℝ k (deRhamHom 𝓘(ℝ, E) M k
        (deRhamCohomology.mk 𝓘(ℝ, E) k (complexClosedCoeff Complex.imCLM φ)))).hom c : ℝ) *
          Complex.I := by
  have h (z : ℂ) (a : RealCohomology M k) :
      ((TopCat.of M).singularKronecker ℝ k (toComplexValues M k z a)).hom c =
        (((TopCat.of M).singularKronecker ℝ k a).hom c : ℝ) * z :=
    (ConcreteCategory.congr_hom (TopCat.singularKronecker_coefficient_naturality (TopCat.of M) ℝ
      (complexCoefficient z) k a) c).trans (Complex.real_smul)
  rw [complexDeRhamHom_mk, map_add]
  exact (congrArg₂ (· + ·) (h 1 _) (h Complex.I _)).trans (by rw [mul_one])

/-- **The complex de Rham homomorphism sends the exterior product to the cup product.** -/
theorem complexDeRhamHom_wedge {k l : ℕ} (φ : complexClosedForms E M k)
    (ψ : complexClosedForms E M l) :
    complexDeRhamHom E M (k + l) (Submodule.Quotient.mk (complexClosedWedge φ ψ)) =
      complexCup M k l (complexDeRhamHom E M k (Submodule.Quotient.mk φ))
        (complexDeRhamHom E M l (Submodule.Quotient.mk ψ)) := by
  let w {m n : ℕ} (a : closedForms 𝓘(ℝ, E) M m) (b : closedForms 𝓘(ℝ, E) M n) :
      closedForms 𝓘(ℝ, E) M (m + n) :=
    ⟨SmoothForm.wedge a.val b.val, SmoothForm.wedge_mem_closedForms a.property b.property⟩
  have hr : complexClosedCoeff Complex.reCLM (complexClosedWedge φ ψ) =
      w (complexClosedCoeff Complex.reCLM φ) (complexClosedCoeff Complex.reCLM ψ) -
        w (complexClosedCoeff Complex.imCLM φ) (complexClosedCoeff Complex.imCLM ψ) :=
    Subtype.ext (re_wedgeWith_mul φ.val ψ.val)
  have hi : complexClosedCoeff Complex.imCLM (complexClosedWedge φ ψ) =
      w (complexClosedCoeff Complex.reCLM φ) (complexClosedCoeff Complex.imCLM ψ) +
        w (complexClosedCoeff Complex.imCLM φ) (complexClosedCoeff Complex.reCLM ψ) :=
    Subtype.ext (im_wedgeWith_mul φ.val ψ.val)
  let T (z : ℂ) (m : ℕ) : closedForms 𝓘(ℝ, E) M m →ₗ[ℝ] ComplexValuedCohomology M m :=
    toComplexValues M m z ∘ₗ deRhamHom 𝓘(ℝ, E) M m ∘ₗ deRhamCohomology.mk 𝓘(ℝ, E) m
  have hT {m : ℕ} (θ : complexClosedForms E M m) :
      complexDeRhamHom E M m (Submodule.Quotient.mk θ) =
        T 1 m (complexClosedCoeff Complex.reCLM θ) +
          T Complex.I m (complexClosedCoeff Complex.imCLM θ) := rfl
  have hw (z z' : ℂ) (a : closedForms 𝓘(ℝ, E) M k) (b : closedForms 𝓘(ℝ, E) M l) :
      complexCup M k l (T z k a) (T z' l b) = T (z * z') (k + l) (w a b) :=
    (complexCup_toComplexValues M k l z z' _ _).trans
      (congrArg (toComplexValues M (k + l) (z * z')) (deRhamHom_wedge a b).symm)
  have hn (a : closedForms 𝓘(ℝ, E) M (k + l)) : T (-1) (k + l) a = -T 1 (k + l) a :=
    toComplexValues_neg M (k + l) 1 _
  rw [hT, hT, hT, hr, hi]
  refine (congrArg₂ (· + ·) (map_sub (T 1 (k + l)) _ _)
    (map_add (T Complex.I (k + l)) _ _)).trans ?_
  simp only [map_add, LinearMap.add_apply, hw, one_mul, mul_one, Complex.I_mul_I, hn]
  abel

end ComplexGeometry.Singular
