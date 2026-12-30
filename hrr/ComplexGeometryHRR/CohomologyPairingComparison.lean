module

public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import AtiyahSinger.Topology.SingularCohomologyCup

@[expose] public section
open CategoryTheory MonoidalCategory
open scoped Simplicial TensorProduct
open AtiyahSinger TauCeti.ChainComplex

namespace IndexInterop.CupComparison
variable (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (p q : ℕ)

theorem front_face_eq : singularCupFrontFace p q =
    SimplexCategory.subinterval 0 p (n := p+q) (by omega) := rfl

theorem back_face_eq : singularCupBackFace p q =
    SimplexCategory.subinterval p q (n := p+q) (by omega) := by
  ext i
  exact Nat.add_comm _ _

theorem tensor_unit_apply :
    (ModuleCat.uliftTensorSelfIso R).inv (ULift.up 1) =
      ((ULift.up 1 : ULift.{0} R) ⊗ₜ[R] (ULift.up 1 : ULift.{0} R)) := by
  apply (ModuleCat.uliftTensorSelfIso R).toLinearEquiv.injective
  change (ModuleCat.uliftTensorSelfIso R).hom _ = (ModuleCat.uliftTensorSelfIso R).hom _
  rw [CategoryTheory.Iso.inv_hom_id_apply, ModuleCat.uliftTensorSelfIso_hom_tmul]
  exact congrArg ULift.up (one_mul (1 : R)).symm

theorem cochain_cup_eq (f : (singularCochains R X).X p) (g : (singularCochains R X).X q) :
    singularCochainCup R X p q f g =
      cupCochain R ((TopCat.of X).alexanderWhitneyDiagonal (ModuleCat.uliftTensorSelfIso R).inv)
        (ModuleCat.uliftTensorSelfIso R).hom p q (p+q) rfl f g := by
  erw [cupCochain_apply]
  apply (singularCochainEquiv R X (p+q)).injective
  funext s
  have t := ConcreteCategory.congr_hom
    ((TopCat.of X).ιChainComplex_alexanderWhitneyDiagonal_f_tensorCochain
      (ModuleCat.uliftTensorSelfIso R).inv (ModuleCat.uliftTensorSelfIso R).hom
        p q (p+q) rfl f g s) (ULift.up (1 : R))
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply, tensor_unit_apply,
    ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.uliftTensorSelfIso_hom_tmul] at t
  refine Eq.trans ?_ t.symm
  change singularCochainEquiv R X (p+q) ((singularCochainEquiv R X (p+q)).symm
    fun y ↦ singularCochainEquiv R X p f
      ((TopCat.toSSet.obj (TopCat.of X)).map (singularCupFrontFace p q).op y) *
      singularCochainEquiv R X q g
      ((TopCat.toSSet.obj (TopCat.of X)).map (singularCupBackFace p q).op y)) s = _
  rw [LinearEquiv.apply_symm_apply, front_face_eq, back_face_eq]
  rfl


theorem cocycle_class_eq (n : ℕ) (a : (singularCochains R X).cycles n) :
    singularCocycleClass R X n (((singularCochains R X).sc n).moduleCatCyclesIso.hom a) =
      (singularCochains R X).homologyπ n a := by
  let S := (singularCochains R X).sc n
  have t := ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_π (S.moduleCatCyclesIso.hom a)
  rw [ModuleCat.comp_apply, Iso.hom_inv_id_apply] at t
  exact t.symm

theorem cocycle_value_eq (n : ℕ) (a : (singularCochains R X).cycles n) :
    (((singularCochains R X).sc n).moduleCatCyclesIso.hom a).val =
      (singularCochains R X).iCycles n a :=
  ConcreteCategory.congr_hom ((singularCochains R X).sc n).moduleCatCyclesIso_hom_i a

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem cohomology_cup_eq (a : singularCohomology R X p) (b : singularCohomology R X q) :
    singularCohomologyCup R X p q a b =
      (TopCat.of X).singularCup R (ModuleCat.uliftTensorSelfIso R).inv
        (ModuleCat.uliftTensorSelfIso R).hom p q (p+q) rfl a b := by
  rw [TauCeti.singularCup_def]
  obtain ⟨f,rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective (singularCochains R X) p a
  obtain ⟨g,rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective (singularCochains R X) q b
  let D := (TopCat.of X).alexanderWhitneyDiagonal (ModuleCat.uliftTensorSelfIso R).inv
  let m := (ModuleCat.uliftTensorSelfIso R).hom
  have h : singularCohomologyCup R X p q ((singularCochains R X).homologyπ p f)
        ((singularCochains R X).homologyπ q g) =
      singularCocycleClass R X (p+q)
        (singularCocycleCup R X p q (((singularCochains R X).sc p).moduleCatCyclesIso.hom f)
          (((singularCochains R X).sc q).moduleCatCyclesIso.hom g)) := by
    rw [← cocycle_class_eq R X p f, ← cocycle_class_eq R X q g]
    exact singularCohomologyCup_cocycleClass R X p q _ _
  refine h.trans (Eq.trans ?_ (cup_homologyπ D m p q (p+q) rfl f g).symm)
  refine Eq.trans ?_ (cocycle_class_eq R X (p+q) (cupCycles R D m p q (p+q) rfl f g))
  apply congrArg (singularCocycleClass R X (p+q))
  apply Subtype.ext
  refine Eq.trans ?_ (cocycle_value_eq R X (p+q) (cupCycles R D m p q (p+q) rfl f g)).symm
  refine Eq.trans ?_ (iCycles_cupCycles D m p q (p+q) rfl f g).symm
  change singularCochainCup R X p q
    (((singularCochains R X).sc p).moduleCatCyclesIso.hom f).val
    (((singularCochains R X).sc q).moduleCatCyclesIso.hom g).val = _
  rw [cocycle_value_eq, cocycle_value_eq]
  exact cochain_cup_eq R X p q _ _

section
open ComplexGeometry ComplexGeometry.Singular
open scoped ContDiff Manifold
variable {E M : Type} {ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] (hd : Module.finrank ℂ E = 2)

/-- Changing the integer-linear structure preserves the cup map, including its dependent types. -/
private theorem singularCup_int_heq (X : Type) [TopologicalSpace X]
    (l₁ l₂ : Linear ℤ (ModuleCat.{0} ℤ))
    (m₁ : letI := l₁; MonoidalLinear ℤ (ModuleCat.{0} ℤ))
    (m₂ : letI := l₂; MonoidalLinear ℤ (ModuleCat.{0} ℤ)) :
    HEq
      (letI := l₁
       letI := m₁
       fun (a b : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ
           integerCoefficients.{0} 2) ↦
         (TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
           (ModuleCat.uliftTensorSelfIso ℤ).hom 2 2 4 rfl a b)
      (letI := l₂
       letI := m₂
       fun (a b : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ
           integerCoefficients.{0} 2) ↦
         (TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
           (ModuleCat.uliftTensorSelfIso ℤ).hom 2 2 4 rfl a b) := by
  cases Subsingleton.elim l₁ l₂
  rfl

private theorem singularCup_int_eq (X : Type) [TopologicalSpace X] :
    (letI : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
     letI : MonoidalLinear ℤ (ModuleCat.{0} ℤ) := inferInstance
     fun (a b : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ
         integerCoefficients.{0} 2) ↦
       (TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
         (ModuleCat.uliftTensorSelfIso ℤ).hom 2 2 4 rfl a b) =
    (letI : Linear ℤ (ModuleCat.{0} ℤ) := Linear.preadditiveIntLinear
     letI : MonoidalLinear ℤ (ModuleCat.{0} ℤ) := MonoidalPreadditive.monoidalLinearInt
     fun (a b : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ
         integerCoefficients.{0} 2) ↦
       (TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
         (ModuleCat.uliftTensorSelfIso ℤ).hom 2 2 4 rfl a b) :=
  eq_of_heq (singularCup_int_heq X ModuleCat.instLinear Linear.preadditiveIntLinear
    (by infer_instance) (by exact MonoidalPreadditive.monoidalLinearInt))

private theorem singularCup_int_compare (X : Type) [TopologicalSpace X]
    (a b : AtiyahSinger.singularCohomology ℤ X 2) :
    AtiyahSinger.singularCohomologyCup ℤ X 2 2 a b =
      (letI : Linear ℤ (ModuleCat.{0} ℤ) := Linear.preadditiveIntLinear
       letI : MonoidalLinear ℤ (ModuleCat.{0} ℤ) := MonoidalPreadditive.monoidalLinearInt
       (TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
         (ModuleCat.uliftTensorSelfIso ℤ).hom 2 2 4 rfl a b) :=
  (cohomology_cup_eq ℤ X 2 2 a b).trans
    (congrFun (congrFun (singularCup_int_eq X) a) b)

/-- Evaluating the cup product in the order of the two line classes gives their intersection number. -/
theorem surface_cup_intersection (L : LineCocycle E M ι) (K : LineCocycle E M κ) :
    ((complexFundamentalOrientation M (r := 1) hd).evalFundamentalClass
      (real_dimension_of_complex (r := 1) hd) integerCoefficients (ContinuousMap.id M)
        (AtiyahSinger.singularCohomologyCup ℤ M 2 2 L.eulerClass K.eulerClass)).down =
      L.intersectionNumber hd K := by
  rw [LineCocycle.intersectionNumber, surfaceIntersectionForm, intersectionForm_apply]
  refine congrArg (fun a : AtiyahSinger.singularCohomology ℤ M 4 ↦
      ((complexFundamentalOrientation M (r := 1) hd).evalFundamentalClass
        (real_dimension_of_complex (r := 1) hd) integerCoefficients (ContinuousMap.id M) a).down)
      (singularCup_int_compare M L.eulerClass K.eulerClass)

end
end IndexInterop.CupComparison
