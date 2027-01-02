module

public import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.Module
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.EncodingNaturality
public import ComplexGeometry.Sheaf.Comparison.ANNS.Resolution.ModuleIterate
import ComplexGeometry.Sheaf.Comparison.ANNS.Resolution.ClassOfCycle

/-!
# The class of a closed form by connecting maps

The Dolbeault comparison sends a closed form `c` of type `(p,q)` to the iterated
connecting map of `c`, as a section of the sheaf of closed forms, times the sign
`(-1)^(q(q+1)/2)`. The coefficients are read as closed forms of type `(p,0)`.
-/

@[expose] public noncomputable section

open TopologicalSpace Set CategoryTheory CategoryTheory.Limits Opposite IsManifold
open scoped ContDiff Manifold Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII
open HolBundle HolBundle.Presentation

namespace ComplexGeometry.ResolutionBoundary

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {M : Type} [TopologicalSpace M]
  {R : Sheaf (Opens.grothendieckTopology ↑(TopCat.of M)) RingCat.{0}}

/-- In degree zero the comparison with additive sheaves is the class of a section. -/
theorem compare_toRightDerivedZero (N : SheafOfModules.{0} R) (z : (globalSections R).obj N) :
    Underlying.compare N 0 ((globalSections R).toRightDerivedZero.app N z) =
      (Sheaf.H.equiv₀.{0} ((Underlying.forgetAb R).obj N)
        (isTerminalTop (α := Opens (TopCat.of M)))).symm z := by
  refine congrArg (Sheaf.H.equiv₀.{0} ((Underlying.forgetAb R).obj N)
    (isTerminalTop (α := Opens (TopCat.of M)))).symm ?_
  exact ConcreteCategory.congr_hom
    ((globalSections R).rightDerivedZeroIsoSelf_inv_hom_id_app N) z

/-- A closed element is a section of the sheaf of cycles. -/
theorem exists_cycle {K : CochainComplex (SheafOfModules.{0} R) ℕ} (q : ℕ)
    (c : (globalSections R).obj (K.X q)) (hc : (globalSections R).map (K.d q (q + 1)) c = 0) :
    ∃ z : (globalSections R).obj (K.cycles q), (globalSections R).map (K.iCycles q) z = c := by
  let F := globalSections R
  let y : (ResolutionCycles.applied F K).cycles q :=
    (ResolutionCycles.applied F K).cyclesMk c (q + 1) (by simp) hc
  refine ⟨(ResolutionCycles.cyclesComparison F K q).inv y,?_⟩
  have h₁ := (Iso.inv_comp_eq (ResolutionCycles.cyclesComparison F K q)).mpr
    (ResolutionCycles.cyclesComparison_i F K q).symm
  exact (ConcreteCategory.congr_hom h₁ y).trans
    (HomologicalComplex.i_cyclesMk (K := ResolutionCycles.applied F K) c (q + 1) (by simp) hc)

end ComplexGeometry.ResolutionBoundary

namespace ComplexGeometry.ANNSComparison.FormSheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) {r : ℕ}
variable {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (ComplexTangent.H r) V)]
variable (P : Presentation (coordinateAtlas E M e) V r) (p q : ℕ)

/-- A closed form on the whole space as a class of degree zero. -/
def closedClass (c : ANNS.NonnegativeCohomology.cycles (P.dbar ⊤ p) q) :
    moduleCohomology (closedFormSheaf E M e P p q) 0 :=
  (moduleCohomologyZero (closedFormSheaf E M e P p q)).symm
    (⟨c.val,c.property⟩ : closedSubmodule P p q ⊤)

/-- The iterated connecting map of the sheaves of closed forms of type `(p,·)`. -/
def closedIterate : moduleCohomology (closedFormSheaf E M e P p q) 0 →ₗ[ℂ]
    moduleCohomology (closedFormSheaf E M e P p 0) q :=
  moduleIterate (shortExact E M e P p) q 0 q (Nat.zero_add q)

/-- The vendored Dolbeault resolution is acyclic for global sections. -/
theorem acyclic : IsAcyclicResolution
    (ResolutionBoundary.globalSections (LocalDeRham.Coeff (TopCat.of M))) (resolution E M e P p)
      (letI := (pure E M e).charted
       letI := (pure E M e).real ∞
       (Dolbeault.diagramA P (pure E M e) p).ι) :=
  letI := (pure E M e).charted
  letI := (pure E M e).real ∞
  smooth_term_acyclic 𝓘(ℝ,ComplexTangent.H n) (TopCat.of M) ⊤
    (Dolbeault.resolutionA P (pure E M e) p)

/-- The map from the coefficients of the resolution to the closed forms of type
`(p,0)`, which keeps the underlying form. -/
def coefficientMap : Dolbeault.additiveSheaf P (pure E M e) p ⟶
    additiveSheaf (closedFormSheaf E M e P p 0) :=
  (Underlying.forgetAb _).map ((acyclic E M e P p).augmentation (ResolutionBoundary.globalSections _)).hom ≫
    cycleMap E M e P p 0

/-- On sections the map keeps the underlying form. -/
theorem coefficientMap_value (U : Opens M)
    (u : (Dolbeault.additiveSheaf P (pure E M e) p).obj.obj (op U)) :
    letI := (pure E M e).charted
    letI := (pure E M e).real ∞
    (show closedSubmodule P p 0 U from (coefficientMap E M e P p).hom.app (op U) u).val =
      LocalDeRham.Diagram.value (Dolbeault.diagramA P (pure E M e) p) (U := U) u :=
  congrArg (fun k : Dolbeault.coeff P (pure E M e) p ⟶ (resolution E M e P p).X 0 ↦
    k.val.app (op U) u)
      (ResolutionSign.augmentation_i (ResolutionBoundary.globalSections _) (acyclic E M e P p))

set_option maxHeartbeats 1600000 in
/-- The class of a closed form in the cohomology of the coefficients is the iterated
connecting map of the form times the sign `(-1)^(q(q+1)/2)`. -/
theorem coefficientMap_resolutionClass [CompactSpace M] {B : HolBundle.Object (coordinateAtlas E M e) r}
    (c : ANNS.NonnegativeCohomology.cycles (B.data.dbar ⊤ p) q) :
    Sheaf.H.map (coefficientMap E M e B.data p) q (resolutionClass E M e q
      (ANNS.NonnegativeCohomology.classOf _ (fun _ v ↦ B.data.dbar_square v) q c)) =
        ResolutionSign.sign q • (show Sheaf.H.{0} (additiveSheaf (closedFormSheaf E M e B.data p 0)) q from
          closedIterate E M e B.data p q (closedClass E M e B.data p q c)) := by
  let := (pure E M e).charted
  let := (pure E M e).real ∞
  let T := ResolutionBoundary.globalSections (LocalDeRham.Coeff (TopCat.of M))
  let K := resolution E M e B.data p
  let h := acyclic E M e B.data p
  let D := Dolbeault.diagramA B.data (pure E M e) p
  obtain ⟨z,hz⟩ := ResolutionBoundary.exists_cycle (K := K) q (c.val : B.data.Form ⊤ p q)
    ((resolution_d E M e B.data p q ⊤ c.val).trans c.property)
  let x := ResolutionBoundary.iterate T h.exact q 0 q (Nat.zero_add q) z
  have h₁ : D.ordinary (Dolbeault.resolutionA B.data (pure E M e) p) q
      ((T.rightDerived q).map (h.augmentation T).inv x) = ResolutionSign.sign q •
        ANNS.NonnegativeCohomology.classOf _ (fun _ v ↦ B.data.dbar_square v) q c :=
    ResolutionBoundary.compare_iterate D.sq D.globalModel h q z c hz
  let N := Dolbeault.coeff B.data (pure E M e) p
  let u : (T.rightDerived q).obj N := (T.rightDerived q).map (h.augmentation T).inv x
  let y := Underlying.compare (K.cycles 0) q x
  let j := (Underlying.forgetAb (LocalDeRham.Coeff (TopCat.of M))).map (h.augmentation T).inv
  have h₂ : (Dolbeault.ordinaryA B.data (pure E M e) p q).symm
      (ANNS.NonnegativeCohomology.classOf _ (fun _ v ↦ B.data.dbar_square v) q c) =
        ResolutionSign.sign q • u := by
    apply (Dolbeault.ordinaryA B.data (pure E M e) p q).injective
    rw [LinearEquiv.apply_symm_apply,map_zsmul]
    refine Eq.trans ?_ (congrArg (ResolutionSign.sign q • ·) h₁).symm
    rw [smul_smul,ResolutionSign.sign_sq,one_smul]
  have h₃ : resolutionClass E M e q
      (ANNS.NonnegativeCohomology.classOf _ (fun _ v ↦ B.data.dbar_square v) q c) =
        ResolutionSign.sign q • Sheaf.H.map j q y :=
    (congrArg (Underlying.compare N q) h₂).trans ((map_zsmul (Underlying.compare N q) _ u).trans
      (congrArg (ResolutionSign.sign q • ·)
        (Underlying.compare_natural (h.augmentation T).inv q x)))
  have h₄ : j ≫ coefficientMap E M e B.data p = cycleMap E M e B.data p 0 := by
    change (Underlying.forgetAb _).map _ ≫ (Underlying.forgetAb _).map _ ≫ _ = _
    rw [← Category.assoc,← Functor.map_comp,Iso.inv_hom_id,CategoryTheory.Functor.map_id,Category.id_comp]
  have h₅ : Sheaf.H.map (cycleMap E M e B.data p q) 0
      (Underlying.compare (K.cycles q) 0 (T.toRightDerivedZero.app (K.cycles q) z)) =
        closedClass E M e B.data p q c := by
    refine (congrArg (Sheaf.H.map (cycleMap E M e B.data p q) 0)
      (ResolutionBoundary.compare_toRightDerivedZero (K.cycles q) z)).trans ?_
    refine (Sheaf.H.equiv₀_symm_naturality (isTerminalTop (α := Opens (TopCat.of M)))
      (cycleMap E M e B.data p q) z).trans ?_
    exact congrArg (moduleCohomologyZero (closedFormSheaf E M e B.data p q)).symm (Subtype.ext hz)
  have h₆ := ResolutionBoundary.compare_iterate_module (shortExact E M e B.data p) h.exact
    (cycleMap E M e B.data p) (termMap E M e B.data p) (cycleMap_inclusion E M e B.data p)
    (toCycles_cycleMap E M e B.data p) q 0 q (Nat.zero_add q) z
  rw [h₃,map_zsmul]
  refine congrArg (ResolutionSign.sign q • ·) ?_
  refine (Sheaf.H.map_comp_apply j (coefficientMap E M e B.data p) y).symm.trans ?_
  rw [h₄]
  exact h₆.trans (congrArg (closedIterate E M e B.data p q) h₅)

end ComplexGeometry.ANNSComparison.FormSheaf
