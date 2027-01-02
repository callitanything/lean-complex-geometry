module

public import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.ClassFormula
public import ComplexGeometry.Sheaf.InverseImage.Restriction.RingSheafEquivalence

/-!
# Coefficients as closed forms

An encoding identifies the sections of a bundle with the forms of type `(p,0)`, with
values in a second bundle, that are closed for the Dolbeault operator. This is an
isomorphism of modules over the holomorphic functions. With it the class of a closed
form is written in the cohomology of the coefficients.
-/

@[expose] public noncomputable section

open TopologicalSpace Set CategoryTheory CategoryTheory.Limits Opposite IsManifold
open scoped ContDiff Manifold Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII
open HolBundle HolBundle.Presentation

namespace ComplexGeometry.ANNSComparison.FormSheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Encoding

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r s : ℕ}
variable {V W : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (ComplexTangent.H r) V)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  [TopologicalSpace (Bundle.TotalSpace (ComplexTangent.H s) W)]
variable {P : Presentation A V r} {Q : Presentation A W s} {p : ℕ}

/-- An encoding on sections, linear over the holomorphic functions. -/
def encodeLinear (C : P.Encoding Q p) (U : Opens X) :
    ANNS.ChapterII.Ringed.Descent.Frame.sec Q.sheaf U →ₗ[A.Ring U] closedSubmodule P p 0 U where
  toFun u := ⟨C.toForm U (Q.fromSheaf U u),(C.kernelEquiv U (Q.fromSheaf U u)).property⟩
  map_add' u v := Subtype.ext (map_add (C.toForm U) (Q.fromSheaf U u) (Q.fromSheaf U v))
  map_smul' f u := Subtype.ext (Form.point_ext fun a x hx hu i ↦ by
    refine (C.toForm_apply _ a hx hu i).trans ?_
    refine Eq.trans ?_ (point_smul f (C.toForm U (Q.fromSheaf U u)) a hx hu i).symm
    rw [C.toForm_apply _ a hx hu i]
    exact congrFun (map_smul (C.read a x) (f.val ⟨x,hu⟩) ((Q.fromSheaf U u).val ⟨x,hu⟩)) i)

theorem bijective_encodeLinear (C : P.Encoding Q p) (U : Opens X) :
    Function.Bijective (encodeLinear C U) :=
  (C.kernelEquiv U).bijective.comp (Q.fromSheaf U).bijective

/-- The encoding as a map of sheaves of modules. -/
def encodeHom (C : P.Encoding Q p) : Q.sheaf ⟶ closedModuleSheaf P p 0 where
  val := { app := fun U ↦ ModuleCat.ofHom
             (X := ANNS.ChapterII.Ringed.Descent.Frame.sec Q.sheaf U.unop)
             (Y := closedSubmodule P p 0 U.unop) (encodeLinear C U.unop)
           naturality := fun {U _} f ↦ ModuleCat.hom_ext (LinearMap.ext fun u ↦
             Subtype.ext (C.natural f.unop.le (Q.fromSheaf U.unop u))) }

instance isIso_encodeHom (C : P.Encoding Q p) : IsIso (encodeHom C) := by
  have h (U : (Opens (TopCat.of X))ᵒᵖ) : IsIso ((encodeHom C).val.app U) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (bijective_encodeLinear C U.unop)
  have : IsIso ((SheafOfModules.forget _).map (encodeHom C)) := by
    let j := PresheafOfModules.isoMk (fun U ↦ asIso ((encodeHom C).val.app U))
      fun {U T} f ↦ (encodeHom C).val.naturality f
    exact inferInstanceAs (IsIso j.hom)
  exact isIso_of_reflects_iso (encodeHom C) (SheafOfModules.forget _)

/-- The sheaf of sections of the encoded bundle is the sheaf of closed forms. -/
def encodeIso (C : P.Encoding Q p) : Q.sheaf ≅ closedModuleSheaf P p 0 := asIso (encodeHom C)

theorem encodeIso_app (C : P.Encoding Q p) (U : Opens X)
    (u : ANNS.ChapterII.Ringed.Descent.Frame.sec Q.sheaf U) :
    (encodeIso C).hom.val.app (op U) u = encodeLinear C U u := rfl

end Encoding

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) {r s p : ℕ}
  {B : HolBundle.Object (coordinateAtlas E M e) r} {F : HolBundle.Object (coordinateAtlas E M e) s}
  {W : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

/-- The coefficients of a comparison as closed forms of type `(p,0)`. -/
def coefficientIso (C : B.data.Encoding F.data p) (i : changeBase E M e W ≅ F.sheaf) :
    W ≅ closedFormSheaf E M e B.data p 0 :=
  HolomorphicOpen.roundTrip (structureIso E M e).symm W ≪≫
    (toLibrary E M e).mapIso (i ≪≫ encodeIso C)

theorem coefficientIso_app (C : B.data.Encoding F.data p) (i : changeBase E M e W ≅ F.sheaf)
    (U : Opens M) (u : HolomorphicModule.onOpen W U) :
    (coefficientIso E M e C i).hom.val.app (op U) u =
      encodeLinear C U (i.hom.val.app (op U) u) := rfl

variable [T2Space M] [CompactSpace M]

/-- The two readings of the coefficients agree. -/
theorem encodedSheafMap_coefficientMap (C : B.data.Encoding F.data p)
    (i : changeBase E M e W ≅ F.sheaf) :
    (encodedSheafMap E M e C i).hom ≫ coefficientMap E M e B.data p =
      additiveSheafMap (coefficientIso E M e C i).hom := by
  let := (pure E M e).charted
  let := (pure E M e).real ∞
  ext U u
  refine Subtype.ext ?_
  let v : ANNS.ChapterII.Ringed.Descent.Frame.sec F.sheaf U.unop := i.hom.val.app U u
  refine (coefficientMap_value E M e B.data p U.unop
    ((encodedSheafMap E M e C i).hom.hom.app U u)).trans ?_
  exact Dolbeault.read_encode (pure E M e) C U.unop (F.data.fromSheaf U.unop v)

/-- The class of a closed form of type `(p,q)` in the cohomology of the coefficients,
read as closed forms of type `(p,0)`, is `(-1)^(q(q+1)/2)` times the image of the form
under `q` connecting maps. -/
theorem encodedEquiv_classOf (C : B.data.Encoding F.data p) (i : changeBase E M e W ≅ F.sheaf)
    (q : ℕ) (c : ANNS.NonnegativeCohomology.cycles (B.data.dbar ⊤ p) q) :
    moduleCohomologyMap q (coefficientIso E M e C i).hom (encodedEquiv E M e B W C i q
      (ANNS.NonnegativeCohomology.classOf _ (fun _ v ↦ B.data.dbar_square v) q c)) =
        ResolutionSign.sign q • closedIterate E M e B.data p q (closedClass E M e B.data p q c) := by
  let x := resolutionClass E M e q
    (ANNS.NonnegativeCohomology.classOf _ (fun _ v ↦ B.data.dbar_square v) q c)
  have h₁ := encodedEquiv_apply E M e C i q
    (ANNS.NonnegativeCohomology.classOf _ (fun _ v ↦ B.data.dbar_square v) q c)
  have h₂ : (encodedSheafMap E M e C i).inv ≫ additiveSheafMap (coefficientIso E M e C i).hom =
      coefficientMap E M e B.data p := by
    rw [← encodedSheafMap_coefficientMap,Iso.inv_hom_id_assoc]
  refine (congrArg (Sheaf.H.map (additiveSheafMap (coefficientIso E M e C i).hom) q) h₁).trans ?_
  refine (Sheaf.H.map_comp_apply _ _ x).symm.trans ?_
  exact (congrArg (fun k ↦ Sheaf.H.map k q x) h₂).trans
    (coefficientMap_resolutionClass E M e p q c)

end ComplexGeometry.ANNSComparison.FormSheaf
