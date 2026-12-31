module

public import ComplexGeometry.Topology.Cohomology.DeRhamCup.SmoothSimplex
public import TauCeti.AlgebraicTopology.SimplicialSet.EilenbergZilber
public import TauCeti.Algebra.Homology.Monoidal.Cup

/-!
# The product cochain of two closed forms

The cochain of the product of two forms, restricted along the shuffle map, is the tensor product
of the two integration cochains. By the Eilenberg–Zilber homotopy its class is therefore the
product of the two classes along the Alexander–Whitney map.
-/

@[expose] public section
noncomputable section
namespace ComplexGeometry.Singular
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial SSet
open TauCeti MeasureTheory HomologicalComplex
open scoped Manifold ContDiff

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N] [ChartedSpace H' N]
  {R S U : ModuleCat.{0} ℝ} (m : R ⊗ S ⟶ U)

theorem shufflePair_productValue {k l n p q : ℕ} (h : k + l = n) (h' : p + q = n)
    (φ : RoughForm I M ℝ k) (ψ : RoughForm J N ℝ l) (σ : SmoothSimplex I M p)
    (τ : SmoothSimplex J N q) :
    shufflePair R S n h' σ τ ≫ chainFunctional m (productValue h φ ψ) =
      shuffleValue m h h' (simplexForm φ σ) (simplexForm ψ τ)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p⦌)) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋q⦌)) := by
  have hy {A : SSet.{0}} {r : ℕ} (x : A _⦋r⦌) :
      (SSet.yonedaEquiv.symm x).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋r⦌)) = x :=
    SSet.yonedaEquiv.apply_symm_apply x
  have hn := shufflePair_map R S (SSet.yonedaEquiv.symm σ) (SSet.yonedaEquiv.symm τ) n h'
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p⦌)) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋q⦌))
  rw [hy, hy] at hn
  rw [← hn, Category.assoc, map_chainFunctional, shuffleValue]
  congr 2
  funext z
  exact productValue_map h φ ψ σ τ z

/-- The cochain of the product of two forms, restricted along the shuffle map, is the tensor
product of the integration cochains. -/
theorem shuffle_productValue [IsManifold I 1 M] [IsManifold J 1 N] {k l n : ℕ} (h : k + l = n)
    {φ : RoughForm I M ℝ k} {ψ : RoughForm J N ℝ l} (hφ : IsSmoothForm I 1 φ)
    (hψ : IsSmoothForm J 1 ψ) :
    (shuffle (smoothSingularSubcomplex I M : SSet) (smoothSingularSubcomplex J N : SSet) R S).f n ≫
        chainFunctional m (productValue h φ ψ) =
      ChainComplex.tensorCochain m
        (chainFunctional (𝟙 R) fun σ : SmoothSimplex I M k ↦ σ.integral φ)
        (chainFunctional (𝟙 S) fun τ : SmoothSimplex J N l ↦ τ.integral ψ) n := by
  refine mapBifunctor.hom_ext fun i j (hij : i + j = n) ↦ tensorChainComplexX_hom_ext fun x y ↦ ?_
  have hl : (ιChainComplex _ x ⊗ₘ ιChainComplex _ y) ≫ ιTensorObj _ _ i j n hij ≫
      (shuffle (smoothSingularSubcomplex I M : SSet)
        (smoothSingularSubcomplex J N : SSet) R S).f n ≫ chainFunctional m (productValue h φ ψ) =
      shuffleValue m h hij (simplexForm φ x) (simplexForm ψ y)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋i⦌)) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋j⦌)) := by
    rw [← shufflePair_productValue, shufflePair, Category.assoc, Category.assoc]
  refine hl.trans ?_
  by_cases hi : i = k
  · obtain rfl := hi
    obtain rfl : j = l := by omega
    rw [shuffleValue_eq m n h (contDiffOn_simplexForm hφ x) (contDiffOn_simplexForm hψ y)]
    refine Eq.symm ((congrArg (CategoryStruct.comp (ιChainComplex _ x ⊗ₘ ιChainComplex _ y))
      (ChainComplex.ιTensorObj_tensorCochain m _ _ n hij)).trans ?_)
    rw [tensorHom_comp_tensorHom_assoc, ι_chainFunctional, ι_chainFunctional,
      integral_eq_flatIntegral, integral_eq_flatIntegral, tensorHom_def,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, smul_smul,
      id_whiskerRight, whiskerLeft_id, Category.id_comp, Linear.smul_comp, Category.id_comp]
  · refine Eq.trans ?_ ((congrArg (CategoryStruct.comp (ιChainComplex _ x ⊗ₘ ιChainComplex _ y))
      (ChainComplex.ιTensorObj_tensorCochain_of_ne_left m _ _ hij hi)).trans comp_zero).symm
    rcases Nat.lt_or_gt_of_ne hi with hi | hi
    · exact shuffleValue_eq_zero_left m h hij hi _ _ (𝟙 _) (𝟙 _)
    · exact shuffleValue_eq_zero_right m h hij (by omega) _ _ (𝟙 _) (𝟙 _)

variable (A B : SSet.{0}) (R S) in
/-- The class of a cocycle on the product of two simplicial sets whose restriction along the
shuffle map is a tensor product of cocycles is the product along the Alexander–Whitney map. -/
theorem homologyπ_eq_cup_of_shuffle {V W : ModuleCat.{0} ℝ} (m : V ⊗ W ⟶ U) {k l n : ℕ}
    (h : k + l = n) (a : ((A.chainComplex R).linearYonedaObj ℝ V).cycles k)
    (b : ((B.chainComplex S).linearYonedaObj ℝ W).cycles l)
    (c : (((A ⊗ B).chainComplex (R ⊗ S)).linearYonedaObj ℝ U).cycles n)
    (a' : (A.chainComplex R).X k ⟶ V) (b' : (B.chainComplex S).X l ⟶ W)
    (c' : ((A ⊗ B).chainComplex (R ⊗ S)).X n ⟶ U)
    (ha : ((A.chainComplex R).linearYonedaObj ℝ V).iCycles k a = a')
    (hb : ((B.chainComplex S).linearYonedaObj ℝ W).iCycles l b = b')
    (hc : (((A ⊗ B).chainComplex (R ⊗ S)).linearYonedaObj ℝ U).iCycles n c = c')
    (h' : (shuffle A B R S).f n ≫ c' = ChainComplex.tensorCochain m a' b' n) :
    (((A ⊗ B).chainComplex (R ⊗ S)).linearYonedaObj ℝ U).homologyπ n c =
      ChainComplex.cup ℝ (alexanderWhitney A B R S) m k l n h
        (((A.chainComplex R).linearYonedaObj ℝ V).homologyπ k a)
        (((B.chainComplex S).linearYonedaObj ℝ W).homologyπ l b) := by
  let K := (A ⊗ B).chainComplex (R ⊗ S)
  let F := ChainComplex.linearYonedaFunctor (α := ℕ) ℝ U
  have hcyc : ChainComplex.cupCycles ℝ (alexanderWhitney A B R S) m k l n h a b =
      cyclesMap (K := K.linearYonedaObj ℝ U) (L := K.linearYonedaObj ℝ U)
        (F.map (X := .op K) (Y := .op K) (alexanderWhitney A B R S ≫ shuffle A B R S).op) n c := by
    apply moduleCat_iCycles_injective
    refine (ChainComplex.iCycles_cupCycles _ m k l n h a b).trans
      (Eq.trans ?_ (moduleCat_iCycles_cyclesMap_apply (K.linearYonedaObj ℝ U) n
        (F.map (alexanderWhitney A B R S ≫ shuffle A B R S).op) c).symm)
    refine (congrArg₂ (fun u v ↦ ChainComplex.cupCochain ℝ (alexanderWhitney A B R S) m k l n h u v)
      ha hb).trans ((ChainComplex.cupCochain_apply _ m k l n h a' b').trans ?_)
    rw [← h']
    refine Eq.trans ?_ (congrArg (fun u : K.X n ⟶ U ↦
      (alexanderWhitney A B R S ≫ shuffle A B R S).f n ≫ u) hc).symm
    rw [HomologicalComplex.comp_f, Category.assoc]
  rw [ChainComplex.cup_homologyπ, hcyc]
  have hh := ConcreteCategory.congr_hom
    (((alexanderWhitneyShuffleHomotopy A B R S).linearYonedaFunctorMap ℝ U).homologyMap_eq n)
    (homologyπ (K.linearYonedaObj ℝ U) n c)
  have h₁ := ConcreteCategory.congr_hom (homologyπ_naturality (K := K.linearYonedaObj ℝ U)
    (L := K.linearYonedaObj ℝ U) (F.map (alexanderWhitney A B R S ≫ shuffle A B R S).op) n) c
  refine Eq.trans ?_ h₁
  refine Eq.trans ?_ hh.symm
  have hid : homologyMap (F.map (𝟙 K).op) n = 𝟙 _ :=
    (congrArg (homologyMap · n) (F.map_id _)).trans (homologyMap_id _ _)
  exact (ConcreteCategory.congr_hom hid _).symm

end ComplexGeometry.Singular
