module

public import ComplexGeometryHRR.CohomologyPairingComparison
public import ComplexGeometry.Topology.Cohomology.DeRhamCup.ClassProduct
public import AtiyahSinger.Topology.SingularCohomologyChangeCoefficients
public import AtiyahSinger.Topology.SingularCohomologyLerayHirsch
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Complex de Rham classes in singular cohomology with complex coefficients

A class with values in `ℂ` on real chains defines a class on complex chains with the same value on
every singular simplex. The comparison respects products and pullback, and therefore so does the
map from complex de Rham cohomology.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open CategoryTheory MonoidalCategory Opposite HomologicalComplex
open ComplexGeometry ComplexGeometry.Singular AtiyahSinger TauCeti.ChainComplex
open scoped Simplicial Manifold ContDiff

variable (X : Type) [TopologicalSpace X]

/-- The cochains on real chains with values in `ℂ`. -/
abbrev valuedCochains : CochainComplex (ModuleCat.{0} ℝ) ℕ :=
  ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℝ ℝ)).linearYonedaObj ℝ
    (ModuleCat.of ℝ ℂ)

variable {X}

/-- The value of a cochain on a singular simplex. -/
def simplexValue {n : ℕ} (u : (valuedCochains X).X n)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) : ℂ :=
  (show ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℝ ℝ)).X n ⟶
    ModuleCat.of ℝ ℂ from u) ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (R := ModuleCat.of ℝ ℝ) σ (1 : ℝ))

theorem simplexValue_d {n : ℕ} (u : (valuedCochains X).X n)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) :
    simplexValue ((valuedCochains X).d n (n + 1) u) σ =
      ∑ i : Fin (n + 2), (-1 : ℂ) ^ (i : ℕ) *
        simplexValue u ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) := by
  change (show ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℝ ℝ)).X n ⟶
    ModuleCat.of ℝ ℂ from u) (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ ≫
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℝ ℝ)).d (n + 1) n) (1 : ℝ)) = _
  rw [SSet.ιChainComplex_d]
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ((-1 : ℤ) ^ (i : ℕ)) • simplexValue u ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) = _
  rw [zsmul_eq_mul]
  norm_num

/-- The value of the coboundary of a complex cochain on a simplex is the alternating sum of the
values on its faces. -/
theorem cochainEquiv_d {n : ℕ} (φ : (singularCochains ℂ X).X n)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) :
    (singularCochainEquiv ℂ X (n + 1) ((singularCochains ℂ X).d n (n + 1) φ) σ).down =
      ∑ i : Fin (n + 2), (-1 : ℂ) ^ (i : ℕ) * (singularCochainEquiv ℂ X n φ
          ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)).down := by
  have h : singularCochainEquiv ℂ X (n + 1) ((singularCochains ℂ X).d n (n + 1) φ) σ =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • singularCochainEquiv ℂ X n φ
        ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) := by
    change (show ((TopCat.toSSet.obj (TopCat.of X)).chainComplex
      (singularCoefficient ℂ)).X n ⟶ singularCoefficient ℂ from φ)
      (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ ≫
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex
        (singularCoefficient ℂ)).d (n + 1) n) (ULift.up 1)) = _
    rw [SSet.ιChainComplex_d]
    simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul,
      LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
    rfl
  rw [h]
  refine (map_sum (ULift.moduleEquiv : ULift.{0} ℂ ≃ₗ[ℂ] ℂ) _ _).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine (map_zsmul (ULift.moduleEquiv : ULift.{0} ℂ ≃ₗ[ℂ] ℂ) _ _).trans ?_
  rw [zsmul_eq_mul]
  norm_num

variable (X) in
/-- The complex cochain with the same values. -/
def complexCochain (n : ℕ) :
    (valuedCochains X).X n →ₛₗ[algebraMap ℝ ℂ] (singularCochains ℂ X).X n where
  toFun u := (singularCochainEquiv ℂ X n).symm fun σ ↦ ULift.up (simplexValue u σ)
  map_add' u v := by
    rw [← map_add]
    rfl
  map_smul' r u := by
    rw [← map_smul]
    refine congrArg _ (funext fun σ ↦ ?_)
    exact congrArg ULift.up Complex.real_smul

theorem complexCochain_apply {n : ℕ} (u : (valuedCochains X).X n)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (singularCochainEquiv ℂ X n (complexCochain X n u) σ).down = simplexValue u σ :=
  congrArg ULift.down (congrFun ((singularCochainEquiv ℂ X n).apply_symm_apply _) σ)

variable (X) in
/-- The comparison of cochain complexes. -/
def complexCochainMap : valuedCochains X ⟶ ((ModuleCat.restrictScalars
    (algebraMap ℝ ℂ)).mapHomologicalComplex (ComplexShape.up ℕ)).obj (singularCochains ℂ X) where
  f n := ModuleCat.semilinearMapAddEquiv (algebraMap ℝ ℂ) ((valuedCochains X).X n)
    ((singularCochains ℂ X).X n) (complexCochain X n)
  comm' n m hnm := by
    obtain rfl : n + 1 = m := hnm
    refine ModuleCat.hom_ext (LinearMap.ext fun u ↦ ?_)
    apply (singularCochainEquiv ℂ X (n + 1)).injective
    funext σ
    apply ULift.ext
    refine (cochainEquiv_d (complexCochain X n u) σ).trans ?_
    refine Eq.trans ?_ (complexCochain_apply ((valuedCochains X).d n (n + 1) u) σ).symm
    rw [simplexValue_d]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [complexCochain_apply]

variable (X) in
/-- The class on complex chains with the same values on singular simplices. -/
def toSingular (n : ℕ) : ComplexValuedCohomology X n →ₛₗ[algebraMap ℝ ℂ] singularCohomology ℂ X n :=
  (ModuleCat.semilinearMapAddEquiv (algebraMap ℝ ℂ) _ _).symm
    (homologyMap (complexCochainMap X) n ≫
      (((singularCochains ℂ X).sc n).mapHomologyIso (ModuleCat.restrictScalars
        (algebraMap ℝ ℂ))).hom)

/-- The class of a cocycle is sent to the class of every complex cocycle with the same values. -/
theorem toSingular_homologyπ {n : ℕ} (a : (valuedCochains X).cycles n)
    (b : singularCocycles ℂ X n)
    (h : ∀ σ, (singularCochainEquiv ℂ X n b.val σ).down =
      simplexValue ((valuedCochains X).iCycles n a) σ) :
    toSingular X n ((valuedCochains X).homologyπ n a) = singularCocycleClass ℂ X n b := by
  let S := (valuedCochains X).sc n
  have t := ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_π (S.moduleCatCyclesIso.hom a)
  rw [ModuleCat.comp_apply, Iso.hom_inv_id_apply] at t
  have hv : (S.moduleCatCyclesIso.hom a).val = (valuedCochains X).iCycles n a :=
    ConcreteCategory.congr_hom S.moduleCatCyclesIso_hom_i a
  have h' := homologyMap_restrictScalars_cocycleClass ℝ ℂ (algebraMap ℝ ℂ) (valuedCochains X)
    (singularCochains ℂ X) (complexCochainMap X) n (S.moduleCatCyclesIso.hom a) b (by
      rw [hv]
      apply (singularCochainEquiv ℂ X n).injective
      funext σ
      apply ULift.ext
      exact (complexCochain_apply _ σ).trans (h σ).symm)
  refine Eq.trans ?_ h'
  exact congrArg (fun c ↦ (((singularCochains ℂ X).sc n).mapHomologyIso (ModuleCat.restrictScalars
    (algebraMap ℝ ℂ))).hom (homologyMap (complexCochainMap X) n c)) t

/-- A cocycle with values in `ℂ` has a complex cocycle with the same values. -/
theorem exists_complexCocycle {n : ℕ} (a : (valuedCochains X).cycles n) :
    ∃ b : singularCocycles ℂ X n, ∀ σ, (singularCochainEquiv ℂ X n b.val σ).down =
      simplexValue ((valuedCochains X).iCycles n a) σ := by
  let S := (valuedCochains X).sc n
  let c := S.moduleCatCyclesIso.hom a
  have hv : c.val = (valuedCochains X).iCycles n a :=
    ConcreteCategory.congr_hom S.moduleCatCyclesIso_hom_i a
  let F := complexCochainMap X
  refine ⟨⟨F.f n c.val, ?_⟩, fun σ ↦ ?_⟩
  · change (singularCochains ℂ X).dFrom n (F.f n c.val) = 0
    have h := congrArg (fun f ↦ f c.val) (F.comm_from n)
    change (singularCochains ℂ X).dFrom n (F.f n c.val) =
      F.next n ((valuedCochains X).dFrom n c.val) at h
    have ha : (valuedCochains X).dFrom n c.val = 0 := c.property
    rw [h, ha, map_zero]
    rfl
  · rw [← hv]
    exact complexCochain_apply c.val σ

/-- Every class with values in `ℂ` has a cocycle and a complex cocycle with the same values. -/
theorem exists_cocycle {n : ℕ} (c : ComplexValuedCohomology X n) :
    ∃ (a : (valuedCochains X).cycles n) (b : singularCocycles ℂ X n),
      (valuedCochains X).homologyπ n a = c ∧ ∀ σ, (singularCochainEquiv ℂ X n b.val σ).down =
        simplexValue ((valuedCochains X).iCycles n a) σ := by
  obtain ⟨a, rfl⟩ := moduleCat_homologyπ_surjective (valuedCochains X) n c
  obtain ⟨b, hb⟩ := exists_complexCocycle a
  exact ⟨a, b, rfl, hb⟩

/-- The comparison sends cup products to cup products. -/
theorem toSingular_cup {k l : ℕ} (a : ComplexValuedCohomology X k)
    (b : ComplexValuedCohomology X l) : toSingular X (k + l) (complexCup X k l a b) =
      singularCohomologyCup ℂ X k l (toSingular X k a) (toSingular X l b) := by
  obtain ⟨a, a', rfl, ha⟩ := exists_cocycle a
  obtain ⟨b, b', rfl, hb⟩ := exists_cocycle b
  rw [toSingular_homologyπ a a' ha, toSingular_homologyπ b b' hb,
    singularCohomologyCup_cocycleClass]
  let D := (TopCat.of X).alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℝ ℝ)).inv
  have hc : complexCup X k l ((valuedCochains X).homologyπ k a) ((valuedCochains X).homologyπ l b) =
      (valuedCochains X).homologyπ (k + l)
        (cupCycles ℝ D complexMultiplication k l (k + l) rfl a b) := by
    rw [complexCup, TauCeti.singularCup_def]
    exact cup_homologyπ D complexMultiplication k l (k + l) rfl a b
  rw [hc]
  refine toSingular_homologyπ _ _ fun σ ↦ ?_
  let f : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℝ ℝ)).X k ⟶
    ModuleCat.of ℝ ℂ := (valuedCochains X).iCycles k a
  let g : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℝ ℝ)).X l ⟶
    ModuleCat.of ℝ ℂ := (valuedCochains X).iCycles l b
  have hi := iCycles_cupCycles D complexMultiplication k l (k + l) rfl a b
  have ht := ConcreteCategory.congr_hom
    ((TopCat.of X).ιChainComplex_alexanderWhitneyDiagonal_f_tensorCochain
      (λ_ (ModuleCat.of ℝ ℝ)).inv complexMultiplication k l (k + l) rfl f g σ) (1 : ℝ)
  have hv : simplexValue ((valuedCochains X).iCycles (k + l)
      (cupCycles ℝ D complexMultiplication k l (k + l) rfl a b)) σ =
      simplexValue ((valuedCochains X).iCycles k a) ((TopCat.toSSet.obj (TopCat.of X)).map
        (SimplexCategory.subinterval 0 k (by omega)).op σ) *
      simplexValue ((valuedCochains X).iCycles l b) ((TopCat.toSSet.obj (TopCat.of X)).map
        (SimplexCategory.subinterval k l (by omega)).op σ) := by
    refine (congrArg (fun u ↦ simplexValue u σ) hi).trans ?_
    rw [cupCochain_apply]
    exact ht
  rw [hv, ← ha, ← hb]
  refine (congrArg ULift.down (congrFun
    ((singularCochainEquiv ℂ X (k + l)).apply_symm_apply _) σ)).trans ?_
  rw [IndexInterop.CupComparison.front_face_eq, IndexInterop.CupComparison.back_face_eq]
  rfl

/-- The comparison commutes with pullback. -/
theorem toSingular_pullback {Y : Type} [TopologicalSpace Y] (f : C(Y, X)) {n : ℕ}
    (c : ComplexValuedCohomology X n) :
    toSingular Y n (TopCat.singularCohomologyMap (TopCat.ofHom f) n c) =
      singularCohomologyPullback ℂ f n (toSingular X n c) := by
  obtain ⟨a, b, rfl, h⟩ := exists_cocycle c
  rw [toSingular_homologyπ a b h, ← singularCocycleClass_pullback]
  let F : valuedCochains X ⟶ valuedCochains Y :=
    SSet.cochainComplexMap (TopCat.toSSet.map (TopCat.ofHom f))
  have hn := ConcreteCategory.congr_hom (homologyπ_naturality F n) a
  refine (congrArg (toSingular Y n) hn).trans ?_
  refine toSingular_homologyπ (cyclesMap F n a) _ fun σ ↦ ?_
  have hi := moduleCat_iCycles_cyclesMap_apply (valuedCochains X) n F a
  have h₁ : simplexValue ((valuedCochains Y).iCycles n (cyclesMap F n a)) σ =
      simplexValue ((valuedCochains X).iCycles n a)
        ((TopCat.toSSet.map (TopCat.ofHom f)).app _ σ) := by
    refine (congrArg (fun u ↦ simplexValue u σ) hi).trans ?_
    exact ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f_assoc _ _
      (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℝ ℝ) σ
      (show ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℝ ℝ)).X n ⟶
        ModuleCat.of ℝ ℂ from (valuedCochains X).iCycles n a)) (1 : ℝ)
  rw [h₁, ← h]
  exact congrArg ULift.down (ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f_assoc _ _
      (TopCat.toSSet.map (TopCat.ofHom f)) (singularCoefficient ℂ) σ
      (show ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (singularCoefficient ℂ)).X n ⟶
        singularCoefficient ℂ from b.val)) (ULift.up 1))

section DeRham

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- The class of a complex de Rham class in singular cohomology with complex coefficients. -/
def deRhamSingular (n : ℕ) : ComplexDeRham E M n →+ singularCohomology ℂ M n :=
  (toSingular M n).toAddMonoidHom.comp (complexDeRhamHom E M n).toAddMonoidHom

variable {E M}

/-- Products of de Rham classes go to cup products. -/
theorem deRhamSingular_product {k l : ℕ} (a : ComplexDeRham E M k) (b : ComplexDeRham E M l) :
    deRhamSingular E M (k + l) (complexDeRhamProduct E M k l a b) =
      singularCohomologyCup ℂ M k l (deRhamSingular E M k a) (deRhamSingular E M l b) :=
  (congrArg (toSingular M (k + l)) (complexDeRhamHom_product a b)).trans (toSingular_cup _ _)

/-- The class of a pullback is the pullback of the class. -/
theorem deRhamSingular_pullback {F N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    [T2Space N] [SigmaCompactSpace N] {f : N → M} (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ f) {n : ℕ}
    (a : ComplexDeRham E M n) : deRhamSingular F N n (complexDeRhamPullback hf n a) =
      singularCohomologyPullback ℂ ⟨f, hf.continuous⟩ n (deRhamSingular E M n a) :=
  (congrArg (toSingular N n) (complexDeRhamHom_pullback hf n a)).trans (toSingular_pullback _ _)

end DeRham

end IndexInterop.ChernWeil
