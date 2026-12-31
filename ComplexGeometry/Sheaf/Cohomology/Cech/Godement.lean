module

public import TauCeti.Topology.Sheaves.Cohomology.Cech
public import TauCeti.Topology.Sheaves.Cohomology.Forget
-- The comparison isomorphisms have no public description on classes of positive degree,
-- so the proofs unfold the vendored definitions.
import all TauCeti.Topology.Sheaves.Cohomology.Forget
import all TauCeti.Topology.Sheaves.Cohomology.Cech
import all TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
import all TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal
import all TauCeti.CategoryTheory.Sites.SheafCohomology.FreeYoneda
import all TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution
import all TauCeti.Algebra.Homology.Ext.AcyclicResolution

/-!
# Čech classes and the Godement resolution

The comparison of Čech cohomology of a sheaf of modules with the cohomology of its
additive sheaf is a composite of natural isomorphisms. On the class given by a
closed section of the Godement resolution it is the class of this section.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TauCeti.Topology

namespace ComplexGeometry.CechComparison

variable {X : TopCat.{0}} {R : Type} [CommRing R]

/-- The additive sheaf of a sheaf of modules. -/
abbrev forgetSheaf : X.Sheaf (ModuleCat.{0} R) ⥤
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  sheafCompose (Opens.grothendieckTopology X) (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})

variable (F : X.Sheaf (ModuleCat.{0} R)) (n : ℕ)

/-- The complex of global sections of the Godement resolution. -/
abbrev godementSections : CochainComplex (ModuleCat.{0} R) ℕ :=
  ((Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{0} R)).mapHomologicalComplex _).obj
    ((godementResolution (ModuleCat.{0} R) X).obj F)

/-- A closed section of the Godement resolution, over the whole space. -/
private abbrev closedSection (z : (godementSections F).cycles n) :
    ((forgetSheaf.obj (((godementResolution (ModuleCat.{0} R) X).obj F).X n)).obj.obj (op ⊤)) :=
  ConcreteCategory.hom ((Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} R)
    isTerminalTop).hom.app (((godementResolution (ModuleCat.{0} R) X).obj F).X n))
      ((godementSections F).iCycles n z)

/-- The part of the comparison after the Godement resolution. -/
private theorem forgetComparison_godement (z : (godementSections F).cycles n) :
    ∃ hs : ((godementForget F).d n (n + 1)).hom.app (op ⊤) (closedSection F n z) = 0,
      (moduleCohomologyForgetComparison X R n).hom.app F
        ((rightDerivedΓIsoGodement n).inv.app F ((godementSections F).homologyπ n z)) =
          (Sheaf.cohomologyPresheafEvaluationIsoFunctorH _ n isTerminalTop).hom.app (forgetSheaf.obj F)
            (Sheaf.H'.resolutionClass (godementForgetι F) (godementForgetι_comp_d F)
              (exact_godementForgetι F) (godementForget_exactAt F) ⊤ (closedSection F n z) hs) := by
  let K := (godementResolution (ModuleCat.{0} R) X).obj F
  let G := forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}
  let Q := ((sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).mapHomologicalComplex
    (.up ℕ)).obj (godementForget F)
  let ev := (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{0}).obj (op ⊤)
  let L := (godementSections F)
  -- the successive cycles
  let z₁ := ((L.sc n).mapCyclesIso G).inv z
  let z₂ := HomologicalComplex.cyclesMap ((moduleForgetChainNatIso X R).hom.app K) n z₁
  let z₃ : (Q.cycles n).obj (op ⊤) := ((Q.sc n).mapCyclesIso ev).hom z₂
  have hi : (Q.iCycles n).app (op ⊤) z₃ = closedSection F n z := by
    have e₁ := ConcreteCategory.congr_hom ((L.sc n).mapCyclesIso_inv_comp_iCycles G) z
    have e₂ := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i ((moduleForgetChainNatIso X R).hom.app K) n) z₁
    have e₃ := ConcreteCategory.congr_hom ((Q.sc n).mapCyclesIso_hom_iCycles ev) z₂
    refine e₃.trans (e₂.trans ?_)
    refine (congrArg (ConcreteCategory.hom (((moduleForgetChainNatIso X R).hom.app K).f n)) e₁).trans ?_
    let γ := Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0} isTerminalTop
    let x := closedSection F n z
    change γ.hom.app (forgetSheaf.obj (K.X n)) (γ.inv.app (forgetSheaf.obj (K.X n)) x) = x
    exact ConcreteCategory.congr_hom (γ.inv_hom_id_app (forgetSheaf.obj (K.X n))) x
  have hs := Sheaf.H'.d_hom_app_iCycles_app n z₃
  rw [hi] at hs
  refine ⟨hs,?_⟩
  have h₀ : (rightDerivedΓIsoGodement n).hom.app F
      ((rightDerivedΓIsoGodement n).inv.app F (L.homologyπ n z)) = L.homologyπ n z :=
    ConcreteCategory.congr_hom ((rightDerivedΓIsoGodement (X := X) (R := R) n).inv_hom_id_app F) _
  have h₁ := ConcreteCategory.congr_hom
    (G.map_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app _ n L) z
  have h₂ := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    ((moduleForgetChainNatIso X R).hom.app K) n) z₁
  have h₃ := ConcreteCategory.congr_hom
    (ev.homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app _ n Q) z₂
  have h₄ := Sheaf.H'.homologyIsoCohomologyPresheaf_hom_app_homologyπ_apply (godementForgetι F)
      (godementForgetι_comp_d F) (exact_godementForgetι F) (godementForget_exactAt F)
      (godementForget_subsingleton_H' F) n (op ⊤) z₃
  have h₅ : Sheaf.H'.resolutionClass (godementForgetι F) (godementForgetι_comp_d F)
      (exact_godementForgetι F) (godementForget_exactAt F) ⊤ ((Q.iCycles n).app (op ⊤) z₃)
        (Sheaf.H'.d_hom_app_iCycles_app n z₃) =
      Sheaf.H'.resolutionClass (godementForgetι F) (godementForgetι_comp_d F)
        (exact_godementForgetι F) (godementForget_exactAt F) ⊤ (closedSection F n z) hs := by
    congr 1
  let a₁ := (G.mapHomologicalComplexCompHomologyFunctorIso (.up ℕ) n).inv.app L
  let a₂ := HomologicalComplex.homologyMap ((moduleForgetChainNatIso X R).hom.app K) n
  let a₃ := (ev.mapHomologicalComplexCompHomologyFunctorIso (.up ℕ) n).hom.app Q
  let a₄ := (Sheaf.H'.homologyIsoCohomologyPresheaf (godementForgetι F)
      (godementForgetι_comp_d F) (exact_godementForgetι F) (godementForget_exactAt F)
      (godementForget_subsingleton_H' F) n).hom.app (op ⊤)
  let a₅ := (Sheaf.cohomologyPresheafEvaluationIsoFunctorH (Opens.grothendieckTopology X) n
    isTerminalTop).hom.app (forgetSheaf.obj F)
  change a₅ (a₄ (a₃ (a₂ (a₁ ((rightDerivedΓIsoGodement n).hom.app F
    ((rightDerivedΓIsoGodement n).inv.app F (L.homologyπ n z))))))) = _
  rw [h₀]
  refine congrArg a₅ ?_
  refine Eq.trans ?_ (h₄.trans h₅)
  refine congrArg a₄ ?_
  refine Eq.trans ?_ h₃
  refine congrArg a₃ ?_
  exact (congrArg a₂ h₁).trans h₂

/-- A global section as a map from the constant sheaf of integers, through the free
abelian sheaf on the whole space. -/
private theorem equiv₀_freeYoneda {A : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (t : A.obj.obj (op ⊤)) :
    Sheaf.H.equiv₀ A (isTerminalTop (α := Opens X)) (Abelian.Ext.mk₀
      ((isTerminalTop (α := Opens X)).freeYonedaSheafIsoConstant.inv ≫
        (TauCeti.CategoryTheory.freeYonedaSheafSectionsEquiv _ ⊤ A).symm t)) = t := by
  let hT := isTerminalTop (α := Opens X)
  let e := TauCeti.CategoryTheory.freeYonedaSheafCorepresentableBy (Opens.grothendieckTopology X) ⊤
  let e' := hT.constantIntegersCorepresentableBy (J := Opens.grothendieckTopology X)
  let f := (TauCeti.CategoryTheory.freeYonedaSheafSectionsEquiv _ ⊤ A).symm t
  have h : e'.homEquiv (hT.freeYonedaSheafIsoConstant.inv ≫ f) = t := by
    rw [e'.homEquiv_comp]
    have hi : e'.homEquiv hT.freeYonedaSheafIsoConstant.inv = e.homEquiv (𝟙 _) := by
      have hu : (e.uniqueUpToIso e').inv = e'.homEquiv.symm (e.homEquiv (𝟙 _)) := rfl
      change e'.homEquiv ((e.uniqueUpToIso e').inv) = _
      rw [hu,Equiv.apply_symm_apply]
    rw [hi,← e.homEquiv_comp,Category.id_comp]
    exact (TauCeti.CategoryTheory.freeYonedaSheafSectionsEquiv _ ⊤ A).apply_symm_apply t
  refine Eq.trans ?_ h
  have h₀ (g : (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of (ULift ℤ)) ⟶ A) : Abelian.Ext.addEquiv₀ (Abelian.Ext.mk₀ g) = g :=
    Abelian.Ext.addEquiv₀.apply_symm_apply g
  exact congrArg (fun g ↦ e'.homEquiv g) (h₀ _)

open TauCeti.CategoryTheory in
/-- In degree one the class of a closed section of a resolution is its image under the
connecting map of the first short exact sequence, without a sign. -/
theorem resolutionClass_one {A : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    {K : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) ℕ}
    (ι : A ⟶ K.X 0) [Mono ι] (hι : ι ≫ K.d 0 1 = 0)
    (hι' : (ShortComplex.mk ι (K.d 0 1) hι).Exact) (hK : ∀ j, K.ExactAt (j + 1))
    (t : (K.cycles 1).obj.obj (op ⊤))
    (ht : (K.d 1 2).hom.app (op ⊤) ((K.iCycles 1).hom.app (op ⊤) t) = 0) :
    (Sheaf.cohomologyPresheafEvaluationIsoFunctorH _ 1 (isTerminalTop (α := Opens X))).hom.app A
      (Sheaf.H'.resolutionClass ι hι hι' hK ⊤ ((K.iCycles 1).hom.app (op ⊤) t) ht) =
        Sheaf.H.δ (K.shortExact_resolution_zero ι hι hι' hK) 0 1 rfl
          ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens X))).symm t) := by
  let hT := isTerminalTop (α := Opens X)
  let J := Opens.grothendieckTopology X
  let a := hT.freeYonedaSheafIsoConstant (J := J)
  let f := (freeYonedaSheafSectionsEquiv J ⊤ (K.cycles 1)).symm t
  have hz : (freeYonedaSheafSectionsEquiv J ⊤ (K.X 1)).symm ((K.iCycles 1).hom.app (op ⊤) t) ≫
      K.d 1 2 = 0 := by
    rw [freeYonedaSheafSectionsEquiv_symm_naturality_right,ht,map_zero]
  have hf : K.liftCycles ((freeYonedaSheafSectionsEquiv J ⊤ (K.X 1)).symm
      ((K.iCycles 1).hom.app (op ⊤) t)) 2 (by simp) hz = f := by
    rw [← cancel_mono (K.iCycles 1),HomologicalComplex.liftCycles_i]
    exact (freeYonedaSheafSectionsEquiv_symm_naturality_right J t (K.iCycles 1)).symm
  have h₅ : Abelian.Ext.mk₀ (a.inv ≫ f) = (Sheaf.H.equiv₀ _ hT).symm t :=
    (Sheaf.H.equiv₀ _ hT).injective ((equiv₀_freeYoneda t).trans
      (AddEquiv.apply_symm_apply _ _).symm)
  rw [← h₅]
  change (Abelian.Ext.mk₀ a.inv).comp ((Abelian.Ext.mk₀ (K.liftCycles _ 2 _ hz)).comp
    (K.shortExact_resolution_zero ι hι hι' hK).extClass (zero_add 1)) (zero_add 1) =
      (Abelian.Ext.mk₀ (a.inv ≫ f)).comp _ (zero_add 1)
  rw [hf,← Abelian.Ext.comp_assoc_of_second_deg_zero,Abelian.Ext.mk₀_comp_mk₀]

/-- The first short exact sequence of the Godement resolution, read in additive sheaves. -/
private theorem godement_first
    (s : (((godementResolution (ModuleCat.{0} R) X).obj F).cycles 1).obj.obj (op ⊤))
    (hw : forgetSheaf.map ((toGodement (ModuleCat.{0} R) X).app F) ≫
      forgetSheaf.map (((godementResolution (ModuleCat.{0} R) X).obj F).toCycles 0 1) = 0)
    (hS : (ShortComplex.mk _ _ hw).ShortExact) :
    ∃ t : ((godementForget F).cycles 1).obj.obj (op ⊤),
      ((godementForget F).iCycles 1).hom.app (op ⊤) t =
        (((godementResolution (ModuleCat.{0} R) X).obj F).iCycles 1).hom.app (op ⊤) s ∧
      Sheaf.H.δ hS 0 1 rfl ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens X))).symm s) =
        Sheaf.H.δ ((godementForget F).shortExact_resolution_zero (godementForgetι F)
          (godementForgetι_comp_d F) (exact_godementForgetι F) (godementForget_exactAt F)) 0 1 rfl
            ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens X))).symm t) := by
  let K := (godementResolution (ModuleCat.{0} R) X).obj F
  let hT := isTerminalTop (α := Opens X)
  let K' := godementForget F
  have hw' : forgetSheaf.map (K.iCycles 1) ≫ K'.d 1 2 = 0 :=
    (forgetSheaf.map_comp (K.iCycles 1) (K.d 1 2)).symm.trans
      ((congrArg _ (K.iCycles_d 1 2)).trans (Functor.map_zero _ _ _))
  let c : forgetSheaf.obj (K.cycles 1) ⟶ K'.cycles 1 :=
    K'.liftCycles (forgetSheaf.map (K.iCycles 1)) 2 (by simp) hw'
  have hc : c ≫ K'.iCycles 1 = forgetSheaf.map (K.iCycles 1) := K'.liftCycles_i _ 2 (by simp) hw'
  let φ : ShortComplex.mk _ _ hw ⟶ ShortComplex.mk (godementForgetι F) (K'.toCycles 0 1)
      (K'.comp_toCycles_eq_zero 1 _ (godementForgetι_comp_d F)) :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := c
      comm₁₂ := (Category.id_comp _).trans (Category.comp_id _).symm
      comm₂₃ := by
        refine (Category.id_comp _).trans ?_
        rw [← cancel_mono (K'.iCycles 1),Category.assoc]
        refine (K'.toCycles_i 0 1).trans (Eq.trans ?_
          (congrArg (forgetSheaf.map (K.toCycles 0 1) ≫ ·) hc).symm)
        exact (congrArg forgetSheaf.map (K.toCycles_i 0 1)).symm.trans (forgetSheaf.map_comp _ _) }
  refine ⟨c.hom.app (op ⊤) s,?_,?_⟩
  · exact congrArg (fun k : forgetSheaf.obj (K.cycles 1) ⟶ K'.X 1 ↦ k.hom.app (op ⊤) s) hc
  · have h := Sheaf.H.δ_naturality 0 1 rfl hS (K'.shortExact_resolution_zero (godementForgetι F)
      (godementForgetι_comp_d F) (exact_godementForgetι F) (godementForget_exactAt F)) φ
        ((Sheaf.H.equiv₀ _ hT).symm s)
    rw [Sheaf.H.equiv₀_symm_naturality] at h
    exact ((Sheaf.H.map_id_apply _).symm).trans h.symm

/-- For the first sequence of the Godement resolution the comparison carries the
connecting map of Čech cohomology to that of the additive sheaves, without a sign. -/
theorem comparison_godement_δ [CompactSpace X] [NormalSpace X]
    (s : (((godementResolution (ModuleCat.{0} R) X).obj F).cycles 1).obj.obj (op ⊤))
    (hw : forgetSheaf.map ((toGodement (ModuleCat.{0} R) X).app F) ≫
      forgetSheaf.map (((godementResolution (ModuleCat.{0} R) X).obj F).toCycles 0 1) = 0)
    (hS : (ShortComplex.mk _ _ hw).ShortExact) :
    (moduleCohomologyForgetComparison X R 1).hom.app F
      ((cechCohomologyIsoRightDerivedΓ 1).hom.app F
        (resolutionCechδ ((toGodementResolution (ModuleCat.{0} R) X).app F) 0 (k := 0) rfl
          (ConcreteCategory.hom (cechCohomologyZeroIso (X := X) (A := ModuleCat.{0} R)
            (((godementResolution (ModuleCat.{0} R) X).obj F).cycles 1)).hom s))) =
      Sheaf.H.δ hS 0 1 rfl ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens X))).symm s) := by
  let K := (godementResolution (ModuleCat.{0} R) X).obj F
  let γ := Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} R) isTerminalTop
  let s' := γ.inv.app (K.cycles 1) s
  have hs' : γ.hom.app (K.cycles 1) s' = s :=
    ConcreteCategory.congr_hom (γ.inv_hom_id_app (K.cycles 1)) s
  have h₁ := ConcreteCategory.congr_hom (cechCohomologyObjIsoOfIsFlasque_succ_hom
    ((toGodementResolution (ModuleCat.{0} R) X).app F)
    (isFlasque_godementResolution_obj_X (ModuleCat.{0} R) X F) 0) s'
  let L := godementSections F
  let y := resolutionCechδ ((toGodementResolution (ModuleCat.{0} R) X).app F) 0 (k := 0) rfl
    (ConcreteCategory.hom (cechCohomologyZeroIso (X := X) (A := ModuleCat.{0} R) (K.cycles 1)).hom s)
  have hd : (Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{0} R)).map (K.iCycles 1) ≫
      L.d 1 2 = 0 :=
    ((Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{0} R)).map_comp (K.iCycles 1)
      (K.d 1 2)).symm.trans ((congrArg _ (K.iCycles_d 1 2)).trans (Functor.map_zero _ _ _))
  let z : L.cycles 1 := L.liftCycles ((Sheaf.Γ (Opens.grothendieckTopology X)
    (ModuleCat.{0} R)).map (K.iCycles 1)) 2 (by simp) hd s'
  have h₂ : (cechCohomologyIsoGodement (X := X) (R := R) 1).hom.app F y = L.homologyπ 1 z := by
    refine Eq.trans ?_ h₁
    change _ = (cechCohomologyIsoGodement (X := X) (R := R) 1).hom.app F
      (resolutionCechδ ((toGodementResolution (ModuleCat.{0} R) X).app F) 0 (k := 0) rfl
        (ConcreteCategory.hom (cechCohomologyZeroIso (X := X) (A := ModuleCat.{0} R)
          (K.cycles 1)).hom (γ.hom.app (K.cycles 1) s')))
    rw [hs']
  obtain ⟨hz,h₃⟩ := forgetComparison_godement F 1 z
  have h₄ : (cechCohomologyIsoRightDerivedΓ 1).hom.app F y =
      (rightDerivedΓIsoGodement 1).inv.app F (L.homologyπ 1 z) :=
    congrArg ((rightDerivedΓIsoGodement (X := X) (R := R) 1).inv.app F) h₂
  refine (congrArg ((moduleCohomologyForgetComparison X R 1).hom.app F) h₄).trans (h₃.trans ?_)
  have hc : closedSection F 1 z = (K.iCycles 1).hom.app (op ⊤) s := by
    have e₁ := ConcreteCategory.congr_hom (L.liftCycles_i _ 2 (by simp) hd) s'
    have e₂ := ConcreteCategory.congr_hom (γ.hom.naturality (K.iCycles 1)) s'
    refine (congrArg (γ.hom.app (K.X 1)) e₁).trans (e₂.trans ?_)
    exact congrArg ((K.iCycles 1).hom.app (op ⊤)) hs'
  obtain ⟨t,ht,hδ⟩ := godement_first F s hw hS
  rw [hδ]
  have hu := hc.trans ht.symm
  have hz' : ((godementForget F).d 1 2).hom.app (op ⊤)
      (((godementForget F).iCycles 1).hom.app (op ⊤) t) = 0 :=
    (congrArg (((godementForget F).d 1 2).hom.app (op ⊤)) hu).symm.trans hz
  refine Eq.trans ?_ (resolutionClass_one (godementForgetι F) (godementForgetι_comp_d F)
    (exact_godementForgetι F) (godementForget_exactAt F) t hz')
  congr 2

/-- There is a short exact sequence `0 → F → G → Z → 0` for which every Čech class of
degree one of `F` is the connecting map of a section of `Z`, and for which the
comparison commutes with the connecting maps. -/
theorem exists_sequence_comparison [CompactSpace X] [NormalSpace X] :
    ∃ (G Z : X.Sheaf (ModuleCat.{0} R)) (i : F ⟶ G) (g : G ⟶ Z) (hw : i ≫ g = 0)
      (hS : (ShortComplex.mk i g hw).ShortExact)
      (hS' : ((ShortComplex.mk i g hw).map forgetSheaf).ShortExact),
      Epi (hS.cechCohomologyδ 0) ∧ ∀ t : Z.obj.obj (op ⊤),
        (moduleCohomologyForgetComparison X R 1).hom.app F
          ((cechCohomologyIsoRightDerivedΓ 1).hom.app F (hS.cechCohomologyδ 0
            (ConcreteCategory.hom (cechCohomologyZeroIso (X := X) (A := ModuleCat.{0} R) Z).hom t))) =
          Sheaf.H.δ hS' 0 1 rfl ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens X))).symm t) := by
  let K := (godementResolution (ModuleCat.{0} R) X).obj F
  let ι := (toGodementResolution (ModuleCat.{0} R) X).app F
  let j : F ⟶ K.X 0 := (toGodement (ModuleCat.{0} R) X).app F
  have hj : j = (CochainComplex.fromSingle₀Equiv K F ι).val :=
    (NatTrans.toResolution_app_f_zero _ F).symm
  have hι : j ≫ K.d 0 1 = 0 := by
    rw [hj]
    exact (CochainComplex.fromSingle₀Equiv K F ι).property
  have hw := K.comp_toCycles_eq_zero 1 j hι
  have hS : (ShortComplex.mk j (K.toCycles 0 1) hw).ShortExact := by
    have : Mono (CochainComplex.fromSingle₀Equiv K F ι).val := inferInstanceAs (Mono (ι.f 0))
    have h := K.shortExact_resolution_zero _ (CochainComplex.fromSingle₀Equiv K F ι).property
      (CochainComplex.exact_f_zero_of_quasiIsoAt ι)
        (fun j ↦ CochainComplex.exactAt_succ_of_quasiIsoAt ι j)
    simpa only [hj] using h
  have hδ : ∀ (i : F ⟶ K.X 0) (_ : i = (CochainComplex.fromSingle₀Equiv K F ι).val)
      (hw : i ≫ K.toCycles 0 1 = 0) (h : (ShortComplex.mk i (K.toCycles 0 1) hw).ShortExact),
      resolutionCechδ ι 0 (k := 0) rfl = h.cechCohomologyδ 0 := by
    rintro _ rfl hw h
    exact resolutionCechδ_zero ι 0 h
  refine ⟨_,_,j,K.toCycles 0 1,hw,hS,Sheaf.shortExact_map_sheafCompose_forget₂_moduleCat hS,?_,
    fun t ↦ ?_⟩
  · rw [← hδ j hj hw hS]
    exact epi_resolutionCechδ ι (isFlasque_godementResolution_obj_X (ModuleCat.{0} R) X F) 0 rfl
  · have h := comparison_godement_δ F t ((forgetSheaf.map_comp j (K.toCycles 0 1)).symm.trans
      ((congrArg forgetSheaf.map hw).trans (Functor.map_zero _ _ _)))
      (Sheaf.shortExact_map_sheafCompose_forget₂_moduleCat hS)
    rw [← hδ j hj hw hS]
    exact h

end ComplexGeometry.CechComparison
