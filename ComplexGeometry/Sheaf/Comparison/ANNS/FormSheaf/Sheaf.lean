module

public import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.Action
public import ANNS.ChapterIII.DolbeaultGrothendieckSmooth
public import ANNS.ChapterIII.FormGluing
public import Oka.LocalImage

/-!
# The sheaves of smooth forms and of closed forms

Smooth forms of type `(p,q)` and closed forms for the Dolbeault operator are
sheaves of modules over the holomorphic functions.
-/

@[expose] public noncomputable section

open TopologicalSpace Set CategoryTheory Opposite
open scoped ContDiff Manifold Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation

namespace ComplexGeometry.ANNSComparison.FormSheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (ComplexTangent.H r) V)]
variable (P : Presentation A V r) (p q : ℕ)

/-- Smooth forms, as a presheaf of modules. -/
def formPresheaf : PresheafOfModules.{0} A.scalarSheaf.obj where
  obj U := ModuleCat.of (A.Ring U.unop) (P.Form U.unop p q)
  map {_ T} f := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (A.scalarSheaf.obj.map f).hom).obj
      (ModuleCat.of (A.Ring T.unop) (P.Form T.unop p q)))
    { toFun := P.restrictForm p q f.unop.le
      map_add' := map_add _
      map_smul' := fun g v ↦ restrict_smul f.unop.le g v }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The sheaf of smooth forms of type `(p,q)`. -/
def formModuleSheaf : SheafOfModules.{0} A.scalarSheaf where
  val := formPresheaf P p q
  isSheaf := (ANNS.ChapterII.definition_3_50_gluing (X := TopCat.of X) _).mpr (by
    intro ι Q s h
    change ∀ i, P.Form (Q i) p q at s
    exact Form.glue Q s h)

variable (U : Opens X) in
/-- Closed forms on an open set, as a submodule. -/
def closedSubmodule : Submodule (A.Ring U) (P.Form U p q) where
  carrier := {v | P.dbar U p q v = 0}
  zero_mem' := map_zero _
  add_mem' {v w} hv hw := (map_add _ v w).trans ((congrArg₂ (· + ·) hv hw).trans (add_zero 0))
  smul_mem' f v hv := (dbar_smul f v).trans ((congrArg (f • ·) hv).trans (smul_zero f))

/-- Closed forms, as a presheaf of modules. -/
def closedPresheaf : PresheafOfModules.{0} A.scalarSheaf.obj where
  obj U := ModuleCat.of (A.Ring U.unop) (closedSubmodule P p q U.unop)
  map {U T} f := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (A.scalarSheaf.obj.map f).hom).obj
      (ModuleCat.of (A.Ring T.unop) (closedSubmodule P p q T.unop)))
    { toFun := fun v ↦ ⟨P.restrictForm p q f.unop.le v.val,
        (show P.dbar T.unop p q (P.restrictForm p q f.unop.le v.val) =
          P.restrictForm p (q + 1) f.unop.le (P.dbar U.unop p q v.val) from rfl).trans
            ((congrArg (P.restrictForm p (q + 1) f.unop.le) v.property).trans (map_zero _))⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun g v ↦ Subtype.ext (restrict_smul f.unop.le g v.val) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The sheaf of closed forms of type `(p,q)`. -/
def closedModuleSheaf : SheafOfModules.{0} A.scalarSheaf where
  val := closedPresheaf P p q
  isSheaf := (ANNS.ChapterII.definition_3_50_gluing (X := TopCat.of X) _).mpr (by
    intro ι Q s h
    change ∀ i, closedSubmodule P p q (Q i) at s
    have hs : Form.Agrees Q fun i ↦ (s i).val := fun i j ↦ congrArg Subtype.val (h i j)
    obtain ⟨v,hv,hu⟩ := Form.glue Q (fun i ↦ (s i).val) hs
    have hd : P.dbar (iSup Q) p q v = 0 := by
      have hz : Form.Agrees Q fun i ↦ (0 : P.Form (Q i) p (q + 1)) := fun i j ↦
        (map_zero _).trans (map_zero _).symm
      refine (Form.glue Q _ hz).unique (fun i ↦ ?_) (fun i ↦ map_zero _)
      exact (congrArg (P.dbar (Q i) p q) (hv i)).trans (s i).property
    exact ⟨⟨v,hd⟩,fun i ↦ Subtype.ext (hv i),fun w hw ↦
      Subtype.ext (hu w.val fun i ↦ congrArg Subtype.val (hw i))⟩)

/-- Closed forms are smooth forms. -/
def closedInclusion : closedModuleSheaf P p q ⟶ formModuleSheaf P p q where
  val := { app := fun U ↦ ModuleCat.ofHom (closedSubmodule P p q U.unop).subtype
           naturality := fun _ ↦ rfl }

/-- The Dolbeault operator with values in closed forms. -/
def dbarClosed : formModuleSheaf P p q ⟶ closedModuleSheaf P p (q + 1) where
  val := { app := fun U ↦ ModuleCat.ofHom
              { toFun := fun v ↦ ⟨P.dbar U.unop p q v,P.dbar_square v⟩
                map_add' := fun v w ↦ Subtype.ext (map_add _ v w)
                map_smul' := fun f v ↦ Subtype.ext (dbar_smul f v) }
           naturality := fun _ ↦ rfl }

/-- Closed forms, smooth forms and the closed forms of the next degree. -/
def closedSequence : ShortComplex (SheafOfModules.{0} A.scalarSheaf) :=
  ShortComplex.mk (closedInclusion P p q) (dbarClosed P p q) (by
    ext U v
    exact Subtype.ext v.property)

/-- Closed forms of type `(p,q+1)` are locally in the image of the Dolbeault
operator, so the sequence is exact. -/
theorem closedSequence_shortExact : (closedSequence P p q).ShortExact := by
  refine ShortComplex.ShortExact.mk' ((Oka.Transfer.exact_iff _).mpr fun U t ht x hx ↦ ?_) ?_ ?_
  · let v : P.Form U p q := t
    have hv : P.dbar U p q v = 0 := congrArg Subtype.val ht
    exact ⟨U,le_rfl,hx,(⟨v,hv⟩ : closedSubmodule P p q U),rfl⟩
  · apply (SheafOfModules.forget A.scalarSheaf).mono_of_mono_map
    apply PresheafOfModules.mono_of_injective
    intro U v w h
    exact Subtype.ext h
  · apply Oka.Transfer.epi_of_lifts
    intro U t x hx
    let v : closedSubmodule P p (q + 1) U := t
    obtain ⟨W,hW,i,hs⟩ := P.lemma_2_114_smooth hx
    obtain ⟨w,hw⟩ := hs v.val v.property
    exact ⟨W,i,hW,(w : P.Form W p q),Subtype.ext hw⟩

end ComplexGeometry.ANNSComparison.FormSheaf
