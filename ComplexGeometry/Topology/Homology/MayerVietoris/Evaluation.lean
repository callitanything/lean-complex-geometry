module

public import ComplexGeometry.Topology.Cohomology.Evaluation.RelativeEvaluation
import ComplexGeometry.Topology.Cohomology.Real.RealChain
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
public import ComplexGeometry.Topology.Cohomology.Real.IntegralValues

/-!
# The connecting maps of Mayer–Vietoris under evaluation

Let `U` and `V` be open sets that cover a space. A homology class is the class of
`x + y` with chains `x` in `U` and `y` in `V`. The connecting map in homology sends it
to the class of `∂x = -∂y`. The connecting map in cohomology is adjoint to it, without
a sign.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology HomologicalComplex Limits MonoidalCategory
open ANNS.AlgebraicTopology

namespace ComplexGeometry.Singular

variable {X : Type} [TopologicalSpace X] {U V : Set X} {n : ℕ}

/-- The map on integral chains induced by an inclusion of a subset. -/
abbrev subsetChain (U : Set X) (n : ℕ) : (chains U).X n ⟶ (chains X).X n :=
  (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
    integerCoefficients.{0}).f n

/-- The map on integral chains induced by an inclusion between subsets. -/
abbrev inclusionChain {A B : Set X} (h : A ⊆ B) (n : ℕ) : (chains A).X n ⟶ (chains B).X n :=
  (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion h)))
    integerCoefficients.{0}).f n

/-- Decompose an element of a direct sum of complexes before applying a map and then
another one. -/
private theorem desc_comp_apply {K L M N : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : K ⟶ M)
    (g : L ⟶ M) (j : M ⟶ N) {f' : K ⟶ N} {g' : L ⟶ N} (hf : f ≫ j = f') (hg : g ≫ j = g')
    (i : ℕ) (p : (K ⊞ L).X i) :
    j.f i ((biprod.desc f g).f i p) =
      f'.f i ((biprod.fst : K ⊞ L ⟶ K).f i p) + g'.f i ((biprod.snd : K ⊞ L ⟶ L).f i p) := by
  have h : biprod.desc f g ≫ j = biprod.fst ≫ f' + biprod.snd ≫ g' := by
    rw [biprod.desc_eq, Preadditive.add_comp, Category.assoc, Category.assoc, hf, hg]
  exact ConcreteCategory.congr_hom (congrArg (fun q ↦ q.f i) h) p

private theorem fst_lift_apply {K L M : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : M ⟶ K)
    (g : M ⟶ L) (i : ℕ) (p : M.X i) :
    (biprod.fst : K ⊞ L ⟶ K).f i ((biprod.lift f g).f i p) = f.f i p :=
  ConcreteCategory.congr_hom (congrArg (fun q : M ⟶ K ↦ q.f i) (biprod.lift_fst f g)) p

private theorem snd_lift_apply {K L M : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : M ⟶ K)
    (g : M ⟶ L) (i : ℕ) (p : M.X i) :
    (biprod.snd : K ⊞ L ⟶ L).f i ((biprod.lift f g).f i p) = g.f i p :=
  ConcreteCategory.congr_hom (congrArg (fun q : M ⟶ L ↦ q.f i) (biprod.lift_snd f g)) p

variable (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)

/-- The connecting map in integral homology. -/
def homologyBoundary (n : ℕ) (u : IntegralHomology X (n + 1)) : IntegralHomology ↥(U ∩ V) n :=
  TopCat.mayerVietorisδ (X := TopCat.of X) integerCoefficients.{0} hU hV hUV (n + 1) n rfl u

/-- Split a homology class into chains in the two open sets. The boundary of the first
chain represents the image under the connecting map. -/
theorem exists_split (u : IntegralHomology X (n + 1)) :
    ∃ (z : (chains X).cycles (n + 1)) (x : (chains U).X (n + 1)) (y : (chains V).X (n + 1))
      (e : (chains ↥(U ∩ V)).cycles n),
      (chains X).homologyπ (n + 1) z = u ∧
      (chains ↥(U ∩ V)).homologyπ n e = homologyBoundary hU hV hUV n u ∧
      (chains X).iCycles (n + 1) z = subsetChain U (n + 1) x + subsetChain V (n + 1) y ∧
      (chains U).d (n + 1) n x =
        inclusionChain Set.inter_subset_left n ((chains ↥(U ∩ V)).iCycles n e) ∧
      (chains V).d (n + 1) n y =
        -inclusionChain Set.inter_subset_right n ((chains ↥(U ∩ V)).iCycles n e) := by
  let R := integerCoefficients.{0}
  let T := TopCat.of X
  let sq := TopCat.isPushout_toSSet_inter_smallSingularSubcomplex (X := T) U V
  let ι := (T.smallSingularSubcomplex ![U, V]).ι
  let c : Fin 2 → Set T := ![U, V]
  have ho : ∀ i, IsOpen (c i) := hU.vecCons hV
  have hc : ⋃ i, c i = Set.univ := (U.iUnion_vecCons_pair V).trans hUV
  let i := TauCeti.smallSingularHomologyIso R c ho hc (n + 1)
  let v := i.inv u
  have hv : SSet.homologyMap ι R (n + 1) v = u := by
    have h := ConcreteCategory.congr_hom i.inv_hom_id u
    exact (ConcreteCategory.congr_hom
      (TauCeti.smallSingularHomologyIso_hom R c ho hc (n + 1)).symm v).trans h
  obtain ⟨e, he⟩ := (chains ↥(U ∩ V)).moduleCat_homologyπ_surjective n
    (homologyBoundary hU hV hUV n u)
  have hδ : (SSet.shortExact_mayerVietoris R sq).δ (n + 1) n rfl v =
      (chains ↥(U ∩ V)).homologyπ n e := by
    rw [he, ← hv]
    have h := ConcreteCategory.congr_hom
      (TopCat.homologyMap_ι_comp_mayerVietorisδ R hU hV hUV (n + 1) n rfl) v
    rw [SSet.mayerVietorisδ_def R sq (n + 1) n rfl] at h
    exact h.symm
  obtain ⟨p, w, hp, hg, hw⟩ :=
    (SSet.shortExact_mayerVietoris R sq).moduleCat_exists_d_eq_of_δ_eq (n + 1) n rfl v e hδ
  let K := chains U
  let L := chains V
  let x : K.X (n + 1) := (biprod.fst : K ⊞ L ⟶ K).f (n + 1) p
  let y : L.X (n + 1) := (biprod.snd : K ⊞ L ⟶ L).f (n + 1) p
  let j := SSet.chainComplexMap ι R
  refine ⟨cyclesMap j (n + 1) w, x, y, e, ?_, he, ?_, ?_, ?_⟩
  · have h := ConcreteCategory.congr_hom (homologyπ_naturality j (n + 1)) w
    refine h.symm.trans ?_
    rw [← hv]
    exact congrArg (homologyMap j (n + 1)) hw
  · have h := ConcreteCategory.congr_hom (cyclesMap_i j (n + 1)) w
    refine h.trans ((congrArg (j.f (n + 1)) hg.symm).trans ?_)
    exact desc_comp_apply _ _ j
      ((((SSet.chainComplexFunctor _).obj R).map_comp _ _).symm.trans
        (congrArg (fun f ↦ SSet.chainComplexMap f R) (TopCat.toSmallSingularSubcomplex_ι _ _)))
      ((((SSet.chainComplexFunctor _).obj R).map_comp _ _).symm.trans
        (congrArg (fun f ↦ SSet.chainComplexMap f R) (TopCat.toSmallSingularSubcomplex_ι _ _)))
      (n + 1) p
  · refine (Hom.comm_apply (biprod.fst : K ⊞ L ⟶ K) (n + 1) n p).trans ?_
    refine (congrArg ((biprod.fst : K ⊞ L ⟶ K).f n) hp).trans ?_
    exact fst_lift_apply _ _ n _
  · refine (Hom.comm_apply (biprod.snd : K ⊞ L ⟶ L) (n + 1) n p).trans ?_
    refine (congrArg ((biprod.snd : K ⊞ L ⟶ L).f n) hp).trans ?_
    exact snd_lift_apply _ _ n _

/-- The connecting map in real cohomology. -/
def cohomologyBoundary (n : ℕ) (c : RealCohomology ↥(U ∩ V) n) : RealCohomology X (n + 1) :=
  TopCat.singularCohomologyMayerVietorisδ (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)
    (X := TopCat.of X) hU hV hUV n (n + 1) rfl c

private theorem d_components {K L M : CochainComplex (ModuleCat.{0} ℝ) ℕ} (f : M ⟶ K)
    (g : M ⟶ L) {i j : ℕ} (p : (K ⊞ L).X i) (z : M.X j)
    (h : ((K ⊞ L).d i j).hom p = ((biprod.lift f g).f j).hom z) :
    (f.f j).hom z = (K.d i j).hom ((biprod.fst : K ⊞ L ⟶ K).f i p) ∧
      (g.f j).hom z = (L.d i j).hom ((biprod.snd : K ⊞ L ⟶ L).f i p) := by
  constructor
  · refine Eq.trans ?_ (Hom.comm_apply (biprod.fst : K ⊞ L ⟶ K) i j p).symm
    refine Eq.trans ?_ (congrArg ((biprod.fst : K ⊞ L ⟶ K).f j) h.symm)
    exact (ConcreteCategory.congr_hom
      (congrArg (fun q : M ⟶ K ↦ q.f j) (biprod.lift_fst f g)) z).symm
  · refine Eq.trans ?_ (Hom.comm_apply (biprod.snd : K ⊞ L ⟶ L) i j p).symm
    refine Eq.trans ?_ (congrArg ((biprod.snd : K ⊞ L ⟶ L).f j) h.symm)
    exact (ConcreteCategory.congr_hom
      (congrArg (fun q : M ⟶ L ↦ q.f j) (biprod.lift_snd f g)) z).symm

private theorem cochain_desc {K L M : CochainComplex (ModuleCat.{0} ℝ) ℕ} (f : K ⟶ M)
    (g : L ⟶ M) (i : ℕ) (p : (K ⊞ L).X i) :
    (biprod.desc f g).f i p = f.f i ((biprod.fst : K ⊞ L ⟶ K).f i p) +
      g.f i ((biprod.snd : K ⊞ L ⟶ L).f i p) :=
  ConcreteCategory.congr_hom (congrArg (fun q : K ⊞ L ⟶ M ↦ q.f i) biprod.desc_eq) p

/-- The map on real chains induced by an inclusion of a subset. -/
abbrev subsetRealChain (U : Set X) (n : ℕ) : (realChains U).X n ⟶ (realChains X).X n :=
  (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
    (𝟙_ (ModuleCat.{0} ℝ))).f n

/-- The map on real chains induced by an inclusion between subsets. -/
abbrev inclusionRealChain {A B : Set X} (h : A ⊆ B) (n : ℕ) :
    (realChains A).X n ⟶ (realChains B).X n :=
  (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion h)))
    (𝟙_ (ModuleCat.{0} ℝ))).f n

private theorem restrict_small (c : Fin 2 → Set (TopCat.of X)) {W : Set X} {i : Fin 2}
    (h : W ⊆ c i) {m : ℕ} (q : (realChains X).X m ⟶ 𝟙_ (ModuleCat.{0} ℝ)) :
    (SSet.chainComplexMap (TopCat.toSmallSingularSubcomplex c h) (𝟙_ (ModuleCat.{0} ℝ))).f m ≫
      (SSet.chainComplexMap ((TopCat.of X).smallSingularSubcomplex c).ι
        (𝟙_ (ModuleCat.{0} ℝ))).f m ≫ q = subsetRealChain W m ≫ q :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ q) (TopCat.chainComplexMap_f_toSmallSingularSubcomplex_ι c h m))

private theorem restrict_cycle (c : Fin 2 → Set (TopCat.of X)) {W : Set X} {i : Fin 2}
    (h : W ⊆ c i) {m : ℕ} (ψ : (realCochains X).cycles m) :
    subsetRealChain W m ≫ (realCochains X).iCycles m ψ =
      ((SSet.cochainComplexMap (R := 𝟙_ (ModuleCat.{0} ℝ)) (k := ℝ) (M := 𝟙_ (ModuleCat.{0} ℝ))
        (TopCat.toSmallSingularSubcomplex c h)).f m).hom
      (((((TopCat.of X).smallSingularSubcomplex c : SSet).chainComplex
        (𝟙_ (ModuleCat.{0} ℝ))).linearYonedaObj ℝ (𝟙_ (ModuleCat.{0} ℝ))).iCycles m
          ((cyclesMap (SSet.cochainComplexMap (R := 𝟙_ (ModuleCat.{0} ℝ)) (k := ℝ)
            (M := 𝟙_ (ModuleCat.{0} ℝ))
              ((TopCat.of X).smallSingularSubcomplex c).ι) m).hom ψ)) := by
  have hw := ConcreteCategory.congr_hom (cyclesMap_i (SSet.cochainComplexMap
    (R := 𝟙_ (ModuleCat.{0} ℝ)) (k := ℝ) (M := 𝟙_ (ModuleCat.{0} ℝ))
      ((TopCat.of X).smallSingularSubcomplex c).ι) m) ψ
  refine Eq.trans ?_ (congrArg _ hw.symm)
  exact (restrict_small c h _).symm

private theorem boundary_small (c : RealCohomology ↥(U ∩ V) n)
    (ψ : (realCochains X).cycles (n + 1))
    (hψ : (realCochains X).homologyπ (n + 1) ψ = cohomologyBoundary hU hV hUV n c) :
    (homologyMap (SSet.cochainComplexMap (R := 𝟙_ (ModuleCat.{0} ℝ)) (k := ℝ)
        (M := 𝟙_ (ModuleCat.{0} ℝ)) ((TopCat.of X).smallSingularSubcomplex ![U, V]).ι)
          (n + 1)).hom (cohomologyBoundary hU hV hUV n c) =
      ((((((TopCat.of X).smallSingularSubcomplex ![U, V] : SSet).chainComplex
        (𝟙_ (ModuleCat.{0} ℝ))).linearYonedaObj ℝ (𝟙_ (ModuleCat.{0} ℝ))).homologyπ
          (n + 1))).hom ((cyclesMap (SSet.cochainComplexMap
        (R := 𝟙_ (ModuleCat.{0} ℝ)) (k := ℝ) (M := 𝟙_ (ModuleCat.{0} ℝ))
          ((TopCat.of X).smallSingularSubcomplex ![U, V]).ι) (n + 1)).hom ψ) := by
  rw [← hψ]
  exact ConcreteCategory.congr_hom (homologyπ_naturality _ (n + 1)) ψ

/-- A class and its image under the connecting map have representatives given by cochains
in the two open sets. -/
theorem exists_cochain_split (c : RealCohomology ↥(U ∩ V) n) :
    ∃ (ψ : (realCochains X).cycles (n + 1)) (φ : (realCochains ↥(U ∩ V)).cycles n)
      (α : (realChains U).X n ⟶ 𝟙_ (ModuleCat.{0} ℝ))
      (β : (realChains V).X n ⟶ 𝟙_ (ModuleCat.{0} ℝ)),
      (realCochains X).homologyπ (n + 1) ψ = cohomologyBoundary hU hV hUV n c ∧
      (realCochains ↥(U ∩ V)).homologyπ n φ = c ∧
      subsetRealChain U (n + 1) ≫ (realCochains X).iCycles (n + 1) ψ =
        (realChains U).d (n + 1) n ≫ α ∧
      subsetRealChain V (n + 1) ≫ (realCochains X).iCycles (n + 1) ψ =
        (realChains V).d (n + 1) n ≫ β ∧
      (realCochains ↥(U ∩ V)).iCycles n φ =
        inclusionRealChain Set.inter_subset_left n ≫ α -
          inclusionRealChain Set.inter_subset_right n ≫ β := by
  let R := 𝟙_ (ModuleCat.{0} ℝ)
  let T := TopCat.of X
  let sq := TopCat.isPushout_toSSet_inter_smallSingularSubcomplex (X := T) U V
  let ι := (T.smallSingularSubcomplex ![U, V]).ι
  let hS := SSet.shortExact_mayerVietorisCochainShortComplex R ℝ R sq
  let j := SSet.cochainComplexMap (R := R) (k := ℝ) (M := R) ι
  obtain ⟨ψ, hψ⟩ := (realCochains X).moduleCat_homologyπ_surjective (n + 1)
    (cohomologyBoundary hU hV hUV n c)
  let w := cyclesMap j (n + 1) ψ
  have hδ : hS.δ n (n + 1) rfl c = (((T.smallSingularSubcomplex ![U, V] :
      SSet).chainComplex R).linearYonedaObj ℝ R).homologyπ (n + 1) w := by
    have h := ConcreteCategory.congr_hom
      (TopCat.singularCohomologyMayerVietorisδ_comp_homologyMap R ℝ R (X := T)
        hU hV hUV n (n + 1) rfl) c
    rw [SSet.mayerVietorisCochainδ_def R ℝ R sq n (n + 1) rfl] at h
    rw [← h]
    exact boundary_small hU hV hUV c ψ hψ
  obtain ⟨p, φ, hp, hg, hφ⟩ := hS.moduleCat_exists_d_eq_of_δ_eq n (n + 1) rfl c w hδ
  let K := realCochains U
  let L := realCochains V
  have h := d_components (K := K) (L := L) _ _ p _ hp
  exact ⟨ψ, φ, (biprod.fst : K ⊞ L ⟶ K).f n p, (biprod.snd : K ⊞ L ⟶ L).f n p, hψ, hφ,
    (restrict_cycle ![U, V] (i := 0) subset_rfl ψ).trans h.1,
    (restrict_cycle ![U, V] (i := 1) subset_rfl ψ).trans h.2,
    hg.symm.trans ((cochain_desc _ _ n p).trans (sub_eq_add_neg _ _).symm)⟩

/-- The connecting maps in real cohomology and in integral homology are adjoint, without a
sign. The sign conventions are the difference `α - β` in cohomology and the boundary of the
part in the first open set in homology. -/
theorem realValues_cohomologyBoundary (c : RealCohomology ↥(U ∩ V) n)
    (u : IntegralHomology X (n + 1)) :
    realValues X (n + 1) (cohomologyBoundary hU hV hUV n c) u =
      realValues ↥(U ∩ V) n c (homologyBoundary hU hV hUV n u) := by
  obtain ⟨z, x, y, e, rfl, he, hz, hx, hy⟩ := exists_split hU hV hUV u
  obtain ⟨ψ, φ, α, β, hψ, rfl, hα, hβ, hφ⟩ := exists_cochain_split hU hV hUV c
  rw [← he, ← hψ, realValues_homologyπ, realValues_homologyπ, hz, realChain_add, map_add]
  have ha := ConcreteCategory.congr_hom hα (realChain U (n + 1) x)
  have hb := ConcreteCategory.congr_hom hβ (realChain V (n + 1) y)
  have hx' := congrArg (realChain U n) hx
  have hy' := congrArg (realChain V n) hy
  rw [realChain_d, realChain_map] at hx'
  rw [realChain_d, realChain_neg, realChain_map] at hy'
  rw [realChain_map, realChain_map, hφ]
  refine (congrArg₂ (· + ·) (ha.trans (congrArg α.hom hx'))
    (hb.trans ((congrArg β.hom hy').trans (map_neg β.hom _)))).trans ?_
  exact (sub_eq_add_neg _ _).symm

open ANNS.Integral.ChainCohomology ANNS.Integral.SimplicialCochains
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open scoped Simplicial

variable {G : Type} [AddCommGroup G]

/-- Let a cocycle be the coboundary of a cochain on the simplices in `U` and vanish on the
simplices in `V`. Its value on a homology class is the value of the cochain on the image
under the connecting map. -/
theorem evalSingular_homologyBoundary (z : SC (G := G) (singularSet X) (n + 1))
    (hz : ∀ s : (singularSet X) _⦋n+1⦌, (∀ y, s.down.hom y ∈ V) → z.val s = 0)
    (w : Cochain (singularSet X) G n)
    (hw : ∀ s : (singularSet X) _⦋n+1⦌, (∀ y, s.down.hom y ∈ U) →
      z.val s = differential (singularSet X) G n w s)
    (a : SC (G := G) (singularSet ↥(U ∩ V)) n)
    (ha : ∀ s, w ((TopCat.toSSet.map (TopCat.ofHom
      (ContinuousMap.subtypeVal (U ∩ V)))).app _ s) = a.val s)
    (u : IntegralHomology X (n + 1)) :
    evalSingular X G (n + 1) (ordinaryClass (TopCat.of X) G (n + 1) z) u =
      simplicialEval a (homologyBoundary hU hV hUV n u) := by
  let kU := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U))
  let kV := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))
  let i := TopCat.toSSet.map (TopCat.ofHom
    (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V))))
  obtain ⟨c, x, y, e, rfl, he, hc, hx, -⟩ := exists_split hU hV hUV u
  rw [← he, evalSingular_ordinaryClass]
  refine (chainEval_homologyπ _ _ c).trans ?_
  rw [hc, map_add]
  refine Eq.trans ?_ (chainEval_homologyπ _ _ e).symm
  have hy : functional z (subsetChain V (n + 1) y) = 0 := by
    have h := DFunLike.congr_fun (functional_restrict kV z) y
    refine h.trans ?_
    have h0 : (restrict kV (n + 1) z).val = 0 := funext fun s ↦
      hz _ fun t ↦ (s.down.hom t).property
    change (functionEquiv _ G (n + 1)).symm (restrict kV (n + 1) z).val y = 0
    rw [h0, map_zero]
    rfl
  let w' := pullback G kU n w
  have hd : (restrict kU (n + 1) z).val = differential _ G n w' := by
    change _ = differential _ G n (pullback G kU n w)
    rw [← pullback_differential]
    exact funext fun s ↦ hw _ fun t ↦ (s.down.hom t).property
  have hx' : functional z (subsetChain U (n + 1) x) =
      (functionEquiv _ G n).symm w' ((chains U).d (n + 1) n x) := by
    refine (DFunLike.congr_fun (functional_restrict kU z) x).trans ?_
    change (functionEquiv _ G (n + 1)).symm (restrict kU (n + 1) z).val x = _
    rw [hd]
    have h := functionEquiv_differential (singularSet U) G n ((functionEquiv _ G n).symm w')
    rw [LinearEquiv.apply_symm_apply] at h
    rw [← h, LinearEquiv.symm_apply_apply]
    rfl
  rw [hy, add_zero, hx', hx]
  have h := DFunLike.congr_fun (functionEquiv_symm_pullback G i n w') ((chains _).iCycles n e)
  refine h.symm.trans ?_
  have h' : pullback G i n w' = a.val := funext ha
  rw [h']
  rfl

end ComplexGeometry.Singular
