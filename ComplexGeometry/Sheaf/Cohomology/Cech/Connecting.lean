module

public import ComplexGeometry.Sheaf.Cohomology.Cech.Godement
public import ComplexGeometry.Sheaf.Cohomology.Connecting.LocalLifts

/-!
# Connecting maps in Čech and derived cohomology

On a compact normal space the comparison of Čech cohomology of sheaves of modules with
the cohomology of their additive sheaves carries the Čech connecting map from degree
zero to degree one to the connecting map of the additive sheaves, without a sign. The
proof compares every short exact sequence with an embedding in an injective sheaf, and
this with the Godement resolution.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TauCeti.Topology

namespace ComplexGeometry.CechComparison

variable {X : TopCat.{0}} {R : Type} [CommRing R] [CompactSpace X] [NormalSpace X]

/-- The comparison of Čech cohomology with the cohomology of the additive sheaf. -/
def comparison (n : ℕ) (F : X.Sheaf (ModuleCat.{0} R)) :
    (cechCohomology X (ModuleCat.{0} R) n).obj F.obj →+ Sheaf.H.{0} (forgetSheaf.obj F) n :=
  AddMonoidHom.mk' (fun x ↦ (moduleCohomologyForgetComparison X R n).hom.app F
    ((cechCohomologyIsoRightDerivedΓ (X := X) (R := R) n).hom.app F x)) fun x y ↦
      (congrArg ((moduleCohomologyForgetComparison X R n).hom.app F) (map_add _ x y)).trans
        (map_add (ConcreteCategory.hom ((moduleCohomologyForgetComparison X R n).hom.app F)) _ _)

theorem comparison_naturality (n : ℕ) {F G : X.Sheaf (ModuleCat.{0} R)} (f : F ⟶ G)
    (x : (cechCohomology X (ModuleCat.{0} R) n).obj F.obj) :
    comparison n G ((cechCohomology X (ModuleCat.{0} R) n).map f.hom x) =
      Sheaf.H.map (forgetSheaf.map f) n (comparison n F x) := by
  have h₁ := ConcreteCategory.congr_hom
    ((cechCohomologyIsoRightDerivedΓ (X := X) (R := R) n).hom.naturality f) x
  have h₂ := ConcreteCategory.congr_hom ((moduleCohomologyForgetComparison X R n).hom.naturality f)
    ((cechCohomologyIsoRightDerivedΓ (X := X) (R := R) n).hom.app F x)
  exact (congrArg ((moduleCohomologyForgetComparison X R n).hom.app G) h₁).trans h₂

/-- A section over the whole space as a Čech class of degree zero. -/
def cechZero (F : X.Sheaf (ModuleCat.{0} R)) (s : F.obj.obj (op ⊤)) :
    (cechCohomology X (ModuleCat.{0} R) 0).obj F.obj :=
  ConcreteCategory.hom (cechCohomologyZeroIso (X := X) (A := ModuleCat.{0} R) F).hom s

omit [CompactSpace X] [NormalSpace X] in
theorem cechZero_naturality {F G : X.Sheaf (ModuleCat.{0} R)} (f : F ⟶ G) (s : F.obj.obj (op ⊤)) :
    (cechCohomology X (ModuleCat.{0} R) 0).map f.hom (cechZero F s) =
      cechZero G (f.hom.app (op ⊤) s) :=
  (ConcreteCategory.congr_hom (cechCohomologyZeroIso_hom_naturality F f) s).symm

omit [CompactSpace X] [NormalSpace X] in
/-- A short exact sequence maps to every embedding of its first term in an injective sheaf. -/
private theorem exists_map_injective {S : ShortComplex (X.Sheaf (ModuleCat.{0} R))}
    (hS : S.ShortExact) {I : X.Sheaf (ModuleCat.{0} R)} [Injective I] (i : S.X₁ ⟶ I) :
    ∃ φ : S ⟶ ShortComplex.mk i (cokernel.π i) (cokernel.condition i), φ.τ₁ = 𝟙 _ := by
  have := hS.mono_f
  have := hS.epi_g
  let b : S.X₂ ⟶ I := Injective.factorThru i S.f
  have hb : S.f ≫ b = i := Injective.comp_factorThru i S.f
  have hz : S.f ≫ b ≫ cokernel.π i = 0 := by rw [← Category.assoc,hb,cokernel.condition]
  let c := hS.gIsCokernel.desc (CokernelCofork.ofπ _ hz)
  have hc : S.g ≫ c = b ≫ cokernel.π i :=
    hS.gIsCokernel.fac (CokernelCofork.ofπ _ hz) WalkingParallelPair.one
  exact ⟨{ τ₁ := 𝟙 _, τ₂ := b, τ₃ := c, comm₁₂ := (Category.id_comp _).trans hb.symm
           comm₂₃ := hc.symm },rfl⟩

private theorem cechδ_map {S T : ShortComplex (X.Sheaf (ModuleCat.{0} R))}
    (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T) (s : S.X₃.obj.obj (op ⊤)) :
    Sheaf.H.map (forgetSheaf.map φ.τ₁) 1 (comparison 1 S.X₁ (hS.cechCohomologyδ 0 (cechZero S.X₃ s))) =
        comparison 1 T.X₁ (hT.cechCohomologyδ 0 (cechZero T.X₃ (φ.τ₃.hom.app (op ⊤) s))) := by
  have h := ConcreteCategory.congr_hom (hS.cechCohomologyδ_naturality hT φ 0) (cechZero S.X₃ s)
  have h' := congrArg (hT.cechCohomologyδ 0) (cechZero_naturality φ.τ₃ s)
  exact (comparison_naturality 1 φ.τ₁ _).symm.trans (congrArg (comparison 1 T.X₁) (h.trans h'))

omit [CompactSpace X] [NormalSpace X] in
private theorem δ_map {S T : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})}
    (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T) (s : S.X₃.obj.obj (op ⊤)) :
    Sheaf.H.map φ.τ₁ 1 (Sheaf.H.δ hS 0 1 rfl
        ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens X))).symm s)) =
      Sheaf.H.δ hT 0 1 rfl ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens X))).symm
        (φ.τ₃.hom.app (op ⊤) s)) := by
  rw [← Sheaf.H.equiv₀_symm_naturality]
  exact (Sheaf.H.δ_naturality 0 1 rfl hS hT φ _).symm

omit [CompactSpace X] [NormalSpace X] in
private theorem cechZero_surjective (F : X.Sheaf (ModuleCat.{0} R)) :
    Function.Surjective (cechZero F) := fun y ↦
  ⟨ConcreteCategory.hom (cechCohomologyZeroIso (X := X) (A := ModuleCat.{0} R) F).inv y,
    ConcreteCategory.congr_hom (cechCohomologyZeroIso (X := X) (A := ModuleCat.{0} R) F).inv_hom_id y⟩

omit [CompactSpace X] [NormalSpace X] in
private theorem cechZero_sub (F : X.Sheaf (ModuleCat.{0} R)) (s t : F.obj.obj (op ⊤)) :
    cechZero F (s - t) = cechZero F s - cechZero F t :=
  map_sub (ConcreteCategory.hom (cechCohomologyZeroIso (X := X) (A := ModuleCat.{0} R) F).hom) s t

omit [CompactSpace X] [NormalSpace X] in
private theorem cechZero_injective (F : X.Sheaf (ModuleCat.{0} R)) :
    Function.Injective (cechZero F) := fun s t h ↦ by
  have hi (x) := ConcreteCategory.congr_hom
    (cechCohomologyZeroIso (X := X) (A := ModuleCat.{0} R) F).hom_inv_id x
  exact (hi s).symm.trans ((congrArg (ConcreteCategory.hom
    (cechCohomologyZeroIso (X := X) (A := ModuleCat.{0} R) F).inv) h).trans (hi t))

/-- Two sections with the same Čech connecting map have the same connecting map. -/
private theorem δ_eq_of_cechδ_eq {T : ShortComplex (X.Sheaf (ModuleCat.{0} R))} (hT : T.ShortExact)
    (hT' : (T.map forgetSheaf).ShortExact) (u v : T.X₃.obj.obj (op ⊤))
    (h : hT.cechCohomologyδ 0 (cechZero T.X₃ u) = hT.cechCohomologyδ 0 (cechZero T.X₃ v)) :
    Sheaf.H.δ hT' 0 1 rfl ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens X))).symm u) =
      Sheaf.H.δ hT' 0 1 rfl ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens X))).symm v) := by
  have hz : hT.cechCohomologyδ 0 (cechZero T.X₃ (u - v)) = 0 := by
    rw [cechZero_sub,map_sub,h,sub_self]
  obtain ⟨y,hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp (hT.cechCohomology_exact₃ 0) _ hz
  obtain ⟨b,rfl⟩ := cechZero_surjective T.X₂ y
  have hb : T.g.hom.app (op ⊤) b = u - v :=
    cechZero_injective T.X₃ ((cechZero_naturality T.g b).symm.trans hy)
  exact δ_eq_of_sub hT' u v b hb

/-- The comparison carries the connecting map of Čech cohomology from degree zero to that
of the additive sheaves, without a sign. The sign is relative to `Sheaf.H.δ`, that is, to
the class of the extension. -/
theorem comparison_δ {S : ShortComplex (X.Sheaf (ModuleCat.{0} R))} (hS : S.ShortExact)
    (hS' : (S.map forgetSheaf).ShortExact) (s : S.X₃.obj.obj (op ⊤)) :
    comparison 1 S.X₁ (hS.cechCohomologyδ 0 (cechZero S.X₃ s)) =
      Sheaf.H.δ hS' 0 1 rfl ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens X))).symm s) := by
  let hX := isTerminalTop (α := Opens X)
  obtain ⟨G,Z,j,g,hw,hG,hG',hep,h₀⟩ := exists_sequence_comparison S.X₁
  let i : S.X₁ ⟶ Injective.under S.X₁ := Injective.ι S.X₁
  let T := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel i }
  have hT' : (T.map forgetSheaf).ShortExact :=
    Sheaf.shortExact_map_sheafCompose_forget₂_moduleCat hT
  obtain ⟨φ,hφ⟩ := exists_map_injective hS i
  obtain ⟨ψ,hψ⟩ := exists_map_injective hG i
  have hid (x : Sheaf.H.{0} (forgetSheaf.obj S.X₁) 1) :
      Sheaf.H.map (forgetSheaf.map (𝟙 S.X₁)) 1 x = x := by
    rw [CategoryTheory.Functor.map_id,Sheaf.H.map_id_apply]
  -- the maps to the injective sequence do not change the classes
  have c₁ := cechδ_map hS hT φ s
  have d₁ := δ_map hS' hT' (forgetSheaf.mapShortComplex.map φ) s
  let u : T.X₃.obj.obj (op ⊤) := φ.τ₃.hom.app (op ⊤) s
  have hT₁ : comparison 1 S.X₁ (hT.cechCohomologyδ 0 (cechZero T.X₃ u)) =
      Sheaf.H.δ hT' 0 1 rfl ((Sheaf.H.equiv₀ _ hX).symm u) := by
    have := (ModuleCat.epi_iff_surjective _).mp hep
    obtain ⟨y,hy⟩ := this (hT.cechCohomologyδ 0 (cechZero T.X₃ u))
    obtain ⟨t,rfl⟩ := cechZero_surjective Z y
    let v : T.X₃.obj.obj (op ⊤) := ψ.τ₃.hom.app (op ⊤) t
    have c₂ := ConcreteCategory.congr_hom (hG.cechCohomologyδ_naturality hT ψ 0) (cechZero Z t)
    have hv : hT.cechCohomologyδ 0 (cechZero T.X₃ v) = hG.cechCohomologyδ 0 (cechZero Z t) := by
      refine (congrArg (hT.cechCohomologyδ 0) (cechZero_naturality ψ.τ₃ t)).symm.trans
        (c₂.symm.trans ?_)
      change (cechCohomology X (ModuleCat.{0} R) 1).map ψ.τ₁.hom _ = _
      rw [hψ]
      exact ConcreteCategory.congr_hom
        ((cechCohomology X (ModuleCat.{0} R) 1).map_id S.X₁.obj) _
    have d₂ := δ_map hG' hT' (forgetSheaf.mapShortComplex.map ψ) t
    have e₂ : Sheaf.H.δ hG' 0 1 rfl ((Sheaf.H.equiv₀ _ hX).symm t) =
        Sheaf.H.δ hT' 0 1 rfl ((Sheaf.H.equiv₀ _ hX).symm v) := by
      refine Eq.trans ?_ d₂
      change _ = Sheaf.H.map (forgetSheaf.map ψ.τ₁) 1 _
      rw [hψ]
      exact (hid _).symm
    rw [δ_eq_of_cechδ_eq hT hT' u v (hy.symm.trans hv.symm),← hy]
    exact (h₀ t).trans e₂
  rw [hφ] at c₁
  refine (hid _).symm.trans (c₁.trans (hT₁.trans (d₁.symm.trans ?_)))
  change Sheaf.H.map (forgetSheaf.map φ.τ₁) 1 _ = _
  rw [hφ]
  exact hid _

end ComplexGeometry.CechComparison
