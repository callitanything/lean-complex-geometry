module

public import ComplexGeometry.Sheaf.Duality.Bundle
public import ComplexGeometry.LineBundle.Cohomology.SerreDuality
public import ComplexGeometry.LineBundle.Morphism.ModuleHom
public import ComplexGeometry.LineBundle.Sheaf.LocalFrames
public import ComplexGeometry.Sheaf.Module.Hom.Frame

/-!
# Serre duality for bundles and for line bundles

For a line bundle `L` the duality for vector bundles is the earlier one,
after the identification of `K ⊗ L^∨` with `Hom(L,K)`. The constant is one.
-/

@[expose] public noncomputable section

open Module TopologicalSpace IsManifold CategoryTheory Opposite
open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterII.Ringed.Modules ANNS.ChapterII.Ringed.RankDescent
open ComplexGeometry ComplexGeometry.ANNSComparison HolomorphicModule AnalyticGeometry.CartanSerre

namespace ComplexGeometry.SerreDuality

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) {ι : Type*} (L : LineCocycle E M ι)

/-- `K ⊗ L^∨` as the line of homomorphisms to the canonical line. -/
def dualLineIso : dualCoefficients E M L.moduleSheaf ≅ (L.homLine (canonicalLine E M)).moduleSheaf :=
  tensorDualIso (canonicalLine E M).moduleSheaf L.hasLocalFrames ≪≫
    (L.homModuleIso (canonicalLine E M)).symm

/-- The bundles used for the two dualities are the same. -/
theorem framedBundle_line :
    framedBundle E M e L.moduleSheaf L.hasLocalFrames = bundle E M e L := rfl

theorem framedBundleIso_line :
    framedBundleIso E M e L.moduleSheaf L.hasLocalFrames = bundleIso E M e L := rfl

/-- The comparison with internal homomorphisms on sections. -/
theorem matchHom_app {κ : Type*} (K : LineCocycle E M κ) (U : Opens M) (a : (L.homLine K).sectionsOn U) :
    (SheafMatch.iso E M e L K).hom.val.app (op U)
      (show (changeBase E M e (L.homLine K).moduleSheaf).val.obj (op U) from a) =
        SheafMatch.internal E M e L K U a := by
  change (((SheafOfModules.forget _).map (SheafMatch.iso E M e L K).hom).app (op U))
    (show (changeBase E M e (L.homLine K).moduleSheaf).val.obj (op U) from a) = _
  simp only [SheafMatch.iso,Functor.preimageIso_hom,Functor.map_preimage]
  rfl

/-- The three descriptions of homomorphisms of line bundles agree: sections of
`Hom(L,K)`, homomorphisms of modules, and internal homomorphisms after the
change of the structure sheaf. -/
theorem homModuleIso_baseChange {κ : Type*} (K : LineCocycle E M κ) :
    (SheafOfModules.restrictScalars (structureIso E M e).hom).mapIso (L.homModuleIso K) ≪≫
      baseChangeHomIso E M e L.moduleSheaf K.moduleSheaf = SheafMatch.iso E M e L K := by
  ext U a
  let V : Opens M := unop U
  let a' : (L.homLine K).sectionsOn V := a
  refine (congrArg ((baseChangeHomIso E M e L.moduleSheaf K.moduleSheaf).hom.val.app (op V))
    (L.homModuleIso_hom_app K a')).trans ?_
  exact (baseChangeHomIso_hom_app E M e L.moduleSheaf K.moduleSheaf V
    (L.homLineToModuleHom K V a')).trans (matchHom_app E M e L K V a').symm

variable {E M} in
/-- On products of sections the homomorphism is given by the two factors. -/
theorem multiplyOn_dualLineIso {U V : Opens M} (b : (canonicalLine E M).sectionsOn U)
    (u : onOpen (moduleDual L.moduleSheaf) U) (h : V ≤ U) (s : L.sectionsOn V) :
    L.multiplyOn (canonicalLine E M) ((dualLineIso E M L).hom.val.app (op U)
      (sectionTensor (A := (canonicalLine E M).moduleSheaf) b u)) h s =
        homAt (N := L.moduleSheaf) (P := (canonicalLine E M).moduleSheaf)
          (rankOneHom (P := (canonicalLine E M).moduleSheaf) b u) h s := by
  let K := canonicalLine E M
  let H := L.homModuleIso K
  let v : onOpen (moduleHom L.moduleSheaf K.moduleSheaf) U := rankOneHom (P := K.moduleSheaf) b u
  let a : (L.homLine K).sectionsOn U := H.inv.val.app (op U) v
  have ha : (dualLineIso E M L).hom.val.app (op U)
      (sectionTensor (A := K.moduleSheaf) b u) = a :=
    congrArg (H.inv.val.app (op U))
      (tensorDualIso_sectionTensor K.moduleSheaf L.hasLocalFrames b u)
  have hv : L.homLineToModuleHom K U a = v :=
    (L.homModuleIso_hom_app K a).symm.trans
      (congrArg (fun k : moduleHom L.moduleSheaf K.moduleSheaf ⟶ moduleHom L.moduleSheaf K.moduleSheaf ↦
        (k.val.app (op U)).hom v) H.inv_hom_id)
  refine (congrArg (fun c ↦ L.multiplyOn K c h s) ha).trans ?_
  exact congrArg (fun w : onOpen (moduleHom L.moduleSheaf K.moduleSheaf) U ↦
    (show K.sectionsOn V from homAt (N := L.moduleSheaf) (P := K.moduleSheaf) w h s)) hv

/-- The first comparison of coefficients on a product, as an internal
homomorphism. -/
private theorem twistBundleIso_line_pure (U : Opens M)
    (w : (Tangent.omega (ANNSComparison.pure E M e) n).val.obj (op U))
    (f : (InternalHom.dual (X := (coordinateAtlas E M e).object.space.toRingedSpace)
      (changeBase E M e L.moduleSheaf)).val.obj (op U)) :
    (SheafMatch.iso E M e L (canonicalLine E M)).hom.val.app (op U)
      ((dualLineIso E M L).hom.val.app (op U) ((twistBundleIso E M e L.moduleSheaf).hom.val.app (op U)
        (pureTensor (X := (coordinateAtlas E M e).object.space.toRingedSpace) (U := U) w f))) =
      ((InternalHom.functor (X := (coordinateAtlas E M e).object.space.toRingedSpace)
        (changeBase E M e L.moduleSheaf)).map (canonicalIso E M e).hom).val.app (op U)
          (InternalHom.rankOne (X := (coordinateAtlas E M e).object.space.toRingedSpace) w f) := by
  let X := (coordinateAtlas E M e).object.space.toRingedSpace
  let K := canonicalLine E M
  let c : K.sectionsOn U := (canonicalIso E M e).hom.val.app (op U) w
  let u : onOpen (moduleDual L.moduleSheaf) U :=
    (baseChangeDualIso E M e L.moduleSheaf).hom.val.app (op U) f
  let a : (L.homLine K).sectionsOn U := (dualLineIso E M L).hom.val.app (op U)
    (sectionTensor (A := K.moduleSheaf) (B := moduleDual L.moduleSheaf) c u)
  rw [twistBundleIso_pure]
  refine (matchHom_app E M e L K U a).trans ?_
  apply InternalHom.ext (X := X)
  intro (V : Opens M) i s
  let s' : L.sectionsOn V := s
  have hm := multiplyOn_dualLineIso L c u i s'
  have hd := dualAt_baseChangeDualIso E M e L.moduleSheaf f i s'
  let z := InternalHom.eval (X := X) f i s
  have hc : (canonicalIso E M e).hom.val.app (op V)
      (z • ANNS.ChapterII.Ringed.Descent.Frame.resM (X := X) i w) =
      (functionsEquiv E M e V z) • K.restrictSections i c :=
    (((canonicalIso E M e).hom.val.app (op V)).hom.map_smul z _).trans
      (congrArg (fun q : K.sectionsOn V ↦ functionsEquiv E M e V z • q)
        (PresheafOfModules.naturality_apply (canonicalIso E M e).hom.val (homOfLE i).op w))
  refine hm.trans (Eq.trans ?_ hc.symm)
  exact congrArg (fun q : HolomorphicFunction E V ↦ q • K.restrictSections i c) hd

private theorem trans_symm_comp {C : Type*} [Category* C] {A B D F : C} (a : A ≅ B) (b : B ≅ D)
    (c : F ≅ D) : (a ≪≫ b ≪≫ c.symm).hom ≫ c.hom = a.hom ≫ b.hom := by simp

/-- The earlier comparison of coefficients, before the last identification. -/
private theorem twistIso_match : (SheafMatch.twistIso E M e L).hom ≫
    (SheafMatch.iso E M e L (canonicalLine E M)).hom =
      (InternalHom.pairing (X := (coordinateAtlas E M e).object.space.toRingedSpace)
        (changeBase E M e L.moduleSheaf)).app (Tangent.omega (ANNSComparison.pure E M e) n) ≫
      (InternalHom.functor (X := (coordinateAtlas E M e).object.space.toRingedSpace)
        (changeBase E M e L.moduleSheaf)).map (canonicalIso E M e).hom := by
  exact trans_symm_comp
    ((InternalHom.proposition_3_108_tensor (rankOne E M e L).finite).app
      (Tangent.omega (ANNSComparison.pure E M e) n))
    ((InternalHom.functor (X := (coordinateAtlas E M e).object.space.toRingedSpace)
      (changeBase E M e L.moduleSheaf)).mapIso (canonicalIso E M e))
    (SheafMatch.iso E M e L (canonicalLine E M))

/-- The coefficient isomorphisms agree. -/
theorem twistBundleIso_line :
    twistBundleIso E M e L.moduleSheaf ≪≫ (SheafOfModules.restrictScalars
      (structureIso E M e).hom).mapIso (dualLineIso E M L) = SheafMatch.twistIso E M e L := by
  apply Iso.ext
  rw [← cancel_mono (SheafMatch.iso E M e L (canonicalLine E M)).hom,twistIso_match]
  apply (SheafOfModules.toSheaf _).map_injective
  apply RingedTensor.additive_ext (X := (coordinateAtlas E M e).object.space.toRingedSpace)
  intro U w f
  refine (twistBundleIso_line_pure E M e L U w f).trans ?_
  exact (congrArg (((InternalHom.functor (X := (coordinateAtlas E M e).object.space.toRingedSpace)
    (changeBase E M e L.moduleSheaf)).map (canonicalIso E M e).hom).val.app (op U))
      (RankDescent.pairing_pure (X := (coordinateAtlas E M e).object.space.toRingedSpace) w f)).symm

private theorem symm_apply_of_trans {G H H' : Type*} [AddCommGroup G] [Module ℂ G] [AddCommGroup H]
    [Module ℂ H] [AddCommGroup H'] [Module ℂ H'] {a : G ≃ₗ[ℂ] H} {b : G ≃ₗ[ℂ] H'} {k : H ≃ₗ[ℂ] H'}
    (h : a.trans k = b) (y : H) : b.symm (k y) = a.symm y := by
  subst h
  simp

/-- The comparison of dual coefficients on sheaf cohomology. -/
theorem groupDualBundle_apply (N : SheafOfModules.{0} (holomorphicStructureSheaf E M)) (l : ℕ)
    (x : Serre.Group (coordinateAtlas E M e)
      (Serre.twist (ANNSComparison.pure E M e) (changeBase E M e N)) l) :
    groupDualBundle E M e N l x = Sheaf.H.map ((SheafOfModules.toSheaf _).map
      (twistBundleIso E M e N).hom) l (Underlying.compare _ l x) :=
  Underlying.compare_natural (twistBundleIso E M e N).hom l x

/-- The earlier comparison of dual coefficients, with the twist in its general form. -/
def twistLineGroup (l : ℕ) : Serre.Group (coordinateAtlas E M e)
    (Serre.twist (ANNSComparison.pure E M e) (changeBase E M e L.moduleSheaf)) l ≃ₗ[ℂ]
      (L.homLine (canonicalLine E M)).cohomology l := groupDualLine E M e L l

private theorem twistLineGroup_apply (l : ℕ) (x : Serre.Group (coordinateAtlas E M e)
      (Serre.twist (ANNSComparison.pure E M e) (changeBase E M e L.moduleSheaf)) l) :
    twistLineGroup E M e L l x = Sheaf.H.map ((SheafOfModules.toSheaf _).map
      (SheafMatch.twistIso E M e L).hom) l (Underlying.compare _ l x) :=
  Underlying.compare_natural (SheafMatch.twistIso E M e L).hom l x

theorem groupDualBundle_line (l : ℕ) :
    (groupDualBundle E M e L.moduleSheaf l).trans (moduleCohomologyEquiv l (dualLineIso E M L)) =
      twistLineGroup E M e L l := by
  apply LinearEquiv.ext
  intro x
  rw [twistLineGroup_apply,← twistBundleIso_line]
  refine (congrArg (moduleCohomologyMap l (dualLineIso E M L).hom)
    (groupDualBundle_apply E M e L.moduleSheaf l x)).trans ?_
  exact (Sheaf.H.map_comp_apply _ _ _).symm

variable [T2Space M] [CompactSpace M]

set_option maxHeartbeats 1400000 in
/-- The earlier duality through the same presentation. -/
private theorem serreCohomologyEquiv_apply {q l : ℕ} (h : q + l = n) (x : L.cohomology q)
    (y : (L.homLine (canonicalLine E M)).cohomology l) :
    L.serreCohomologyEquiv e h x y =
      groupEquiv (ANNSComparison.pure E M e) (bundleIso E M e L) h
        ((groupComparison E M e L.moduleSheaf q).symm x) ((twistLineGroup E M e L l).symm y) := rfl

/-- For a line bundle this is the earlier duality, with constant one. -/
theorem serreDualityEquiv_line {q l : ℕ} (h : q + l = n) (x : L.cohomology q)
    (y : moduleCohomology (dualCoefficients E M L.moduleSheaf) l) :
    serreDualityEquiv E M e L.moduleSheaf L.hasLocalFrames h x y =
      L.serreCohomologyEquiv e h x (moduleCohomologyEquiv l (dualLineIso E M L) y) := by
  have h₀ : serreDualityEquiv E M e L.moduleSheaf L.hasLocalFrames h =
      serreDualityOf E M e (bundleIso E M e L) h := rfl
  rw [h₀,serreDualityOf_apply,serreCohomologyEquiv_apply]
  exact congrArg _ (symm_apply_of_trans (groupDualBundle_line E M e L l) y).symm

end ComplexGeometry.SerreDuality
