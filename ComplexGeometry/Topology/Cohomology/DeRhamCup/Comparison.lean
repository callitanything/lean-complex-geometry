module

public import ComplexGeometry.Manifold.OneForm.Cohomology.RealDeRhamClass
public import ComplexGeometry.Topology.Cohomology.DeRhamCup.ProductCochain
public import TauCeti.Geometry.Manifold.DeRham.Wedge
public import TauCeti.Geometry.Manifold.SmoothSingular.SingularCohomology
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import ComplexGeometry.Topology.Cohomology.DeRhamCup.ChainFunctional

/-!
# The de Rham homomorphism is multiplicative

The de Rham homomorphism sends the exterior product of closed forms to the cup product, in all
degrees and without a sign. The conventions are the following: the exterior product of one-forms
is `φ(v)ψ(w) - φ(w)ψ(v)`, the cup product evaluates the first factor on the front face and the
second on the back face, and the coboundary of a cochain is its composite with the boundary.
-/

@[expose] public section
noncomputable section
namespace ComplexGeometry.Singular
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial SSet
open TauCeti MeasureTheory HomologicalComplex
open scoped Manifold ContDiff

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

/-- The Alexander–Whitney diagonal of a simplicial set. For singular simplices it is that of the
space, by `alexanderWhitneyDiagonal_eq`. It is needed also for the smooth simplices. -/
def simplicialDiagonal (K : SSet.{0}) {R S T : ModuleCat.{0} ℝ} (u : T ⟶ R ⊗ S) :
    K.chainComplex T ⟶ K.chainComplex R ⊗ K.chainComplex S :=
  (((SSet.chainComplexFunctor (ModuleCat.{0} ℝ)).map u).app K ≫
    chainComplexMap (CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K)) (R ⊗ S)) ≫
      alexanderWhitney K K R S

private theorem comp_squares {C : Type*} [Category* C] {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : C}
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} {f₃ : X₃ ⟶ Y₃} {f₄ : X₄ ⟶ Y₄} {a : X₁ ⟶ X₂} {b : X₂ ⟶ X₃}
    {c : X₃ ⟶ X₄} {a' : Y₁ ⟶ Y₂} {b' : Y₂ ⟶ Y₃} {c' : Y₃ ⟶ Y₄} (h₁ : f₁ ≫ a' = a ≫ f₂)
    (h₂ : f₂ ≫ b' = b ≫ f₃) (h₃ : f₃ ≫ c' = c ≫ f₄) :
    f₁ ≫ (a' ≫ b') ≫ c' = ((a ≫ b) ≫ c) ≫ f₄ := by
  rw [Category.assoc, reassoc_of% h₁, reassoc_of% h₂, h₃]
  simp only [Category.assoc]

theorem simplicialDiagonal_naturality {K L : SSet.{0}} (f : K ⟶ L) {R S T : ModuleCat.{0} ℝ}
    (u : T ⟶ R ⊗ S) : chainComplexMap f T ≫ simplicialDiagonal L u =
      simplicialDiagonal K u ≫ HomologicalComplex.tensorHom (chainComplexMap f R)
        (chainComplexMap f S) := by
  have hf : f ≫ CartesianMonoidalCategory.lift (𝟙 L) (𝟙 L) =
      CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K) ≫ (f ⊗ₘ f) := by simp
  have h₁ := ((SSet.chainComplexFunctor (ModuleCat.{0} ℝ)).map u).naturality f
  have h₂ : chainComplexMap f (R ⊗ S) ≫
      chainComplexMap (CartesianMonoidalCategory.lift (𝟙 L) (𝟙 L)) (R ⊗ S) =
      chainComplexMap (CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K)) (R ⊗ S) ≫
        chainComplexMap (f ⊗ₘ f) (R ⊗ S) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hf]
  have h₃ := alexanderWhitney_naturality R S f f
  exact comp_squares h₁ h₂ h₃

theorem alexanderWhitneyDiagonal_eq (X : TopCat.{0}) {R S T : ModuleCat.{0} ℝ} (u : T ⟶ R ⊗ S) :
    X.alexanderWhitneyDiagonal u = simplicialDiagonal (TopCat.toSSet.obj X) u := by
  rw [TauCeti.alexanderWhitneyDiagonal_def, simplicialDiagonal, Category.assoc,
    TopCat.alexanderWhitney_def, ← Functor.map_comp_assoc]
  congr 3

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

theorem integrationCochain_eq_chainFunctional {k : ℕ} (φ : RoughForm I M ℝ k) :
    integrationCochain (R := ℝ) φ =
      chainFunctional (𝟙 (ModuleCat.of ℝ ℝ)) fun σ : SmoothSimplex I M k ↦ σ.integral φ := by
  refine chainComplex_hom_ext fun σ ↦ ?_
  rw [ι_chainFunctional]
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  exact (integrationCochain_ιChainComplex φ σ 1).trans (by simp)

private theorem productValue_diagonal {k l : ℕ} (φ : RoughForm I M ℝ k) (ψ : RoughForm I M ℝ l)
    (σ : SmoothSimplex I M (k + l)) :
    productValue rfl φ ψ ((CartesianMonoidalCategory.lift (𝟙 (smoothSingularSubcomplex I M : SSet))
      (𝟙 (smoothSingularSubcomplex I M : SSet))).app _ σ) =
      σ.integral (φ.wedge ψ) := by
  rw [integral_eq_flatIntegral, productValue, flatWedgeIntegral, flatIntegral,
    vertexPullback_id, vertexPullback_id]
  simp only [simplexForm_wedge]
  rfl

/-- The cocycle on pairs of smooth simplices of the product of two closed forms. -/
private def productCocycle [IsManifold I 2 M] {k l : ℕ} (φ : closedForms I M k)
    (ψ : closedForms I M l) :
    ((((smoothSingularSubcomplex I M : SSet) ⊗ (smoothSingularSubcomplex I M : SSet)).chainComplex
      (ModuleCat.of ℝ ℝ ⊗ ModuleCat.of ℝ ℝ)).linearYonedaObj ℝ (ModuleCat.of ℝ ℝ)).cycles (k + l) :=
  HomologicalComplex.moduleCatCyclesMk _
    (chainFunctional (λ_ (ModuleCat.of ℝ ℝ)).hom (productValue rfl φ.val.val ψ.val.val))
    (k + l + 1) (CochainComplex.next ℕ (k + l)) (by
      refine (ChainComplex.linearYonedaObj_d_apply (k + l) (k + l + 1) _).trans ?_
      refine (d_chainFunctional _ _).trans ?_
      refine Eq.trans (congrArg _ (funext fun z ↦ ?_)) (chainFunctional_zero _)
      exact sum_faces_productValue rfl (φ.val.isSmoothForm.of_le (by simp))
        (ψ.val.isSmoothForm.of_le (by simp)) ((mem_closedForms I φ.val).mp φ.property)
        ((mem_closedForms I ψ.val).mp ψ.property) z)

private theorem iCycles_productCocycle [IsManifold I 2 M] {k l : ℕ} (φ : closedForms I M k)
    (ψ : closedForms I M l) :
    ((((smoothSingularSubcomplex I M : SSet) ⊗ (smoothSingularSubcomplex I M : SSet)).chainComplex
      (ModuleCat.of ℝ ℝ ⊗ ModuleCat.of ℝ ℝ)).linearYonedaObj ℝ (ModuleCat.of ℝ ℝ)).iCycles (k + l)
        (productCocycle φ ψ) =
      chainFunctional (λ_ (ModuleCat.of ℝ ℝ)).hom (productValue rfl φ.val.val ψ.val.val) :=
  iCycles_moduleCatCyclesMk _ _ _ _ _ _

variable (I M) in
/-- Integration of closed forms over smooth simplices is multiplicative on cohomology. -/
theorem integration_wedge [IsManifold I 2 M] {k l : ℕ} (φ : closedForms I M k)
    (ψ : closedForms I M l) :
    deRhamCohomology.integration I M (k + l) (deRhamCohomology.mk I (k + l)
        ⟨SmoothForm.wedge φ.val ψ.val, SmoothForm.wedge_mem_closedForms φ.property ψ.property⟩) =
      ChainComplex.cup ℝ (simplicialDiagonal (smoothSingularSubcomplex I M : SSet)
          (λ_ (ModuleCat.of ℝ ℝ)).inv) (λ_ (ModuleCat.of ℝ ℝ)).hom k l (k + l) rfl
        (deRhamCohomology.integration I M k (deRhamCohomology.mk I k φ))
        (deRhamCohomology.integration I M l (deRhamCohomology.mk I l ψ)) := by
  let K : SSet.{0} := smoothSingularSubcomplex I M
  let P := ModuleCat.of ℝ ℝ
  let e : K.chainComplex P ⟶ (K ⊗ K).chainComplex (P ⊗ P) :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℝ)).map (λ_ P).inv).app K ≫
      chainComplexMap (CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K)) (P ⊗ P)
  have : IsManifold I 1 M := .of_le one_le_two
  have hφ : IsSmoothForm I 1 φ.val.val := φ.val.isSmoothForm.of_le (by simp)
  have hψ : IsSmoothForm I 1 ψ.val.val := ψ.val.isSmoothForm.of_le (by simp)
  have hp := homologyπ_eq_cup_of_shuffle P P K K (λ_ P).hom rfl (integrationCocycle I M k φ)
    (integrationCocycle I M l ψ) (productCocycle φ ψ) _ _ _
    ((iCycles_integrationCocycle I M k φ).trans
      (integrationCochain_eq_chainFunctional _))
    ((iCycles_integrationCocycle I M l ψ).trans
      (integrationCochain_eq_chainFunctional _))
    (iCycles_productCocycle φ ψ) (shuffle_productValue (λ_ P).hom rfl hφ hψ)
  rw [deRhamCohomology.integration_mk, deRhamCohomology.integration_mk,
    deRhamCohomology.integration_mk]
  refine Eq.trans ?_ (ChainComplex.cup_precomp (alexanderWhitney K K P P) (λ_ P).hom e k l (k + l)
    rfl _ _).symm
  refine Eq.trans ?_ (congrArg _ hp)
  have hn := ConcreteCategory.congr_hom (homologyπ_naturality
    (K := ((K ⊗ K).chainComplex (P ⊗ P)).linearYonedaObj ℝ P)
    (L := (K.chainComplex P).linearYonedaObj ℝ P)
    ((ChainComplex.linearYonedaFunctor ℝ P).map e.op) (k + l)) (productCocycle φ ψ)
  refine Eq.trans (congrArg _ ?_) hn.symm
  apply moduleCat_iCycles_injective
  refine (iCycles_integrationCocycle I M (k + l) _).trans ?_
  refine Eq.trans ?_ (moduleCat_iCycles_cyclesMap_apply _ _ _ _).symm
  refine Eq.trans ?_ (congrArg (fun u : ((K ⊗ K).chainComplex (P ⊗ P)).X (k + l) ⟶ P ↦
    e.f (k + l) ≫ u) (iCycles_productCocycle φ ψ)).symm
  have hm := map_chainFunctional (λ_ P).hom (CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K))
    (productValue (rfl : k + l = k + l) φ.val.val ψ.val.val)
  refine Eq.trans ?_ (((Category.assoc _ _ _).trans
    (congrArg (CategoryStruct.comp (((SSet.chainComplexFunctor (ModuleCat.{0} ℝ)).map
      (λ_ P).inv).app K |>.f (k + l))) hm)).symm)
  refine (integrationCochain_eq_chainFunctional _).trans (chainComplex_hom_ext fun σ ↦ ?_)
  rw [ι_chainFunctional, ιChainComplex_chainComplexFunctor_map_app_f_assoc, ι_chainFunctional,
    productValue_diagonal, Linear.comp_smul, Iso.inv_hom_id, SmoothForm.coe_wedge]

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]

/-- **The de Rham homomorphism sends the exterior product of closed forms to the cup product of
their classes**, in all degrees and without a sign. -/
theorem deRhamHom_wedge {k l : ℕ} (φ : closedForms I M k) (ψ : closedForms I M l) :
    deRhamHom I M (k + l) (realDeRhamClassOfModel I M (k + l)
        ⟨SmoothForm.wedge φ.val ψ.val, SmoothForm.wedge_mem_closedForms φ.property ψ.property⟩) =
      (TopCat.of M).singularCup ℝ (λ_ (ModuleCat.of ℝ ℝ)).inv (λ_ (ModuleCat.of ℝ ℝ)).hom
        k l (k + l) rfl (deRhamHom I M k (realDeRhamClassOfModel I M k φ))
          (deRhamHom I M l (realDeRhamClassOfModel I M l ψ)) := by
  change deRhamHom I M (k + l) (deRhamCohomology.mk I (k + l)
        ⟨SmoothForm.wedge φ.val ψ.val, SmoothForm.wedge_mem_closedForms φ.property ψ.property⟩) =
      (TopCat.of M).singularCup ℝ (λ_ (ModuleCat.of ℝ ℝ)).inv (λ_ (ModuleCat.of ℝ ℝ)).hom
        k l (k + l) rfl (deRhamHom I M k (deRhamCohomology.mk I k φ))
          (deRhamHom I M l (deRhamCohomology.mk I l ψ))
  let K : SSet.{0} := smoothSingularSubcomplex I M
  let P := ModuleCat.of ℝ ℝ
  have hinj : Function.Injective (homologyMap (cochainComplexMap (R := P) (k := ℝ) (M := P)
      (smoothSingularSubcomplex I M).ι) (k + l)) := by
    rw [← smoothSingularCohomologyIso_hom]
    exact (smoothSingularCohomologyIso I M P ℝ P (k + l)).toLinearEquiv.injective
  rw [TauCeti.singularCup_def]
  apply hinj
  have hr {n : ℕ} (c : deRhamCohomology I M n) :
      homologyMap (cochainComplexMap (R := P) (k := ℝ) (M := P) (smoothSingularSubcomplex I M).ι) n
        (deRhamHom I M n c) = deRhamCohomology.integration I M n c :=
    homologyMap_cochainComplexMap_deRhamHom I M n c
  have hD : chainComplexMap (smoothSingularSubcomplex I M).ι P ≫
      (TopCat.of M).alexanderWhitneyDiagonal (λ_ P).inv =
      simplicialDiagonal K (λ_ P).inv ≫ HomologicalComplex.tensorHom
        (chainComplexMap (smoothSingularSubcomplex I M).ι P)
        (chainComplexMap (smoothSingularSubcomplex I M).ι P) := by
    rw [alexanderWhitneyDiagonal_eq]
    exact simplicialDiagonal_naturality _ _
  have hn := ChainComplex.cup_naturality (k := ℝ) (M := P) (N := P) (P := P)
    _ (λ_ P).hom _ _ _ _ hD k l (k + l) rfl
    (deRhamHom I M k (deRhamCohomology.mk I k φ)) (deRhamHom I M l (deRhamCohomology.mk I l ψ))
  refine Eq.trans ?_ ((congrArg₂ (fun u v ↦ ChainComplex.cup ℝ (simplicialDiagonal K (λ_ P).inv)
    (λ_ P).hom k l (k + l) rfl u v) (hr (deRhamCohomology.mk I k φ))
      (hr (deRhamCohomology.mk I l ψ))).symm.trans hn)
  refine Eq.trans ?_ (integration_wedge I M φ ψ)
  exact hr _

end ComplexGeometry.Singular
