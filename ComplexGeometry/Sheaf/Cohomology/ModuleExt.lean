module

public import ComplexGeometry.Sheaf.Cohomology.Connecting.Basic
import ComplexGeometry.Sheaf.Cohomology.InjectiveAcyclic
public import ComplexGeometry.Sheaf.Module.Tensor.Maps
public import ANNS.ChapterII.SheafModuleColimits
public import ANNS.ChapterII.UnderlyingComparison
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import ComplexGeometry.Sheaf.Cohomology.CohomologyZero

/-!
# Cohomology as extensions of modules

Extensions of the structure sheaf by a module, in the category of modules
over holomorphic functions, are the cohomology of the module. The comparison
forgets the module structure and composes with the constant section one. Hence
it is compatible with composition of extensions, in particular with maps of
modules and connecting homomorphisms. It is bijective by dimension shifting.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Site

universe w' w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}]
  [HasExt.{w', max u w, max (max u v) (w + 1)} (Sheaf J AddCommGrpCat.{w})]
  {F G K : Sheaf J AddCommGrpCat.{w}} {p q r s t n : ℕ}

/-- Extensions of additive sheaves, in the category used by `Sheaf.H`. -/
abbrev sheafExt (F G : Sheaf J AddCommGrpCat.{w}) (q : ℕ) : Type w' := Ext F G q

/-- Composition of a cohomology class with an extension of sheaves. -/
def sheafComp (h : p + q = n) : Sheaf.H F p →+ sheafExt F G q →+ Sheaf.H G n :=
  Ext.bilinearComp _ F G p q n h

theorem sheafComp_assoc (x : Sheaf.H F p) (y : sheafExt F G q) (z : sheafExt G K r)
    (h : p + q = n) (k : n + r = t) (i : q + r = s) (j : p + s = t) :
    sheafComp k (sheafComp h x y) z = sheafComp j x (y.comp z i) :=
  Ext.comp_assoc _ y z h i (by omega)

end Site

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]

instance preservesFiniteColimits_toSheaf :
    PreservesFiniteColimits (SheafOfModules.toSheaf.{0} (holomorphicStructureSheaf E M)) :=
  have := ANNS.ChapterII.SheafModules.toSheaf_preservesColimits (holomorphicStructureSheaf E M)
  inferInstance

variable {A B C D : SheafOfModules.{0} (holomorphicStructureSheaf E M)} {p q r s t n : ℕ}

/-- Extensions in the category of modules over holomorphic functions. -/
abbrev moduleExt (B C : SheafOfModules.{0} (holomorphicStructureSheaf E M)) (q : ℕ) : Type :=
  Ext.{0} B C q

/-- Extensions of the additive sheaves of two modules. -/
abbrev additiveExt (B C : SheafOfModules.{0} (holomorphicStructureSheaf E M)) (q : ℕ) : Type :=
  sheafExt.{0} ((SheafOfModules.toSheaf _).obj B) ((SheafOfModules.toSheaf _).obj C) q

/-- Forget the action of the functions on an extension. -/
def moduleExt.toAdditive : moduleExt B C q →+ additiveExt B C q :=
  (SheafOfModules.toSheaf.{0} (holomorphicStructureSheaf E M)).mapExtAddHom B C q

theorem moduleExt.toAdditive_comp (y : moduleExt B C p) (z : moduleExt C D q) (h : p + q = n) :
    toAdditive (y.comp z h) = (toAdditive y).comp (toAdditive z) h :=
  Ext.mapExactFunctor_comp _ y z h

theorem moduleExt.toAdditive_mk₀ (f : B ⟶ C) :
    toAdditive (Ext.mk₀ f) = Ext.mk₀ (additiveSheafMap f) := Ext.mapExactFunctor_mk₀ _ f

theorem moduleExt.toAdditive_extClass
    {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M))}
    (hS : S.ShortExact) : toAdditive hS.extClass = (Oka.Grauert.under_exact hS).extClass :=
  Ext.mapExactFunctor_extClass _ hS

/-- Composition of a cohomology class with an extension of additive sheaves. -/
def moduleCohomologyComp (h : p + q = n) :
    moduleCohomology B p →+ additiveExt B C q →+ moduleCohomology C n :=
  sheafComp h

theorem moduleCohomologyComp_assoc (x : moduleCohomology B p) (y : additiveExt B C q)
    (z : additiveExt C D r) (h : p + q = n) (k : n + r = t) (i : q + r = s) (j : p + s = t) :
    moduleCohomologyComp k (moduleCohomologyComp h x y) z =
      moduleCohomologyComp j x (y.comp z i) :=
  sheafComp_assoc x y z h k i j

variable (E M) in
/-- The constant function one as a class of degree zero. -/
def moduleCohomologyOne : moduleCohomology (unitModule E M) 0 :=
  (moduleCohomologyZero (unitModule E M)).symm (1 : HolomorphicFunction E (⊤ : Opens M))

/-- Forget the module structure and compose with the constant section one. -/
def extToCohomology : moduleExt (unitModule E M) B q →+ moduleCohomology B q :=
  (moduleCohomologyComp (zero_add q) (moduleCohomologyOne E M)).comp moduleExt.toAdditive

/-- Compatibility with composition of extensions. -/
theorem extToCohomology_comp (y : moduleExt (unitModule E M) B p) (z : moduleExt B C q)
    (h : p + q = n) : extToCohomology (y.comp z h) =
      moduleCohomologyComp h (extToCohomology y) z.toAdditive :=
  (congrArg (moduleCohomologyComp (zero_add n) (moduleCohomologyOne E M))
    (moduleExt.toAdditive_comp y z h)).trans
      (moduleCohomologyComp_assoc _ _ _ (zero_add p) h h (zero_add n)).symm

theorem extToCohomology_map (f : B ⟶ C) (y : moduleExt (unitModule E M) B q) :
    extToCohomology (y.comp (Ext.mk₀ f) (add_zero q)) =
      moduleCohomologyMap q f (extToCohomology y) :=
  (extToCohomology_comp y (Ext.mk₀ f) (add_zero q)).trans
    (congrArg (moduleCohomologyComp (add_zero q) (extToCohomology y)) (moduleExt.toAdditive_mk₀ f))

/-- Multiplication by a constant, on extensions through the coefficients. -/
theorem extToCohomology_scalarEnd (c : ℂ) (y : moduleExt (unitModule E M) B q) :
    extToCohomology (y.comp (Ext.mk₀ (scalarEnd B c)) (add_zero q)) = c • extToCohomology y :=
  extToCohomology_map (scalarEnd B c) y

theorem extToCohomology_δ {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M))}
    (hS : S.ShortExact) (y : moduleExt (unitModule E M) S.X₃ q) :
    extToCohomology (y.comp hS.extClass rfl) = moduleCohomologyδ hS q (extToCohomology y) :=
  (extToCohomology_comp y hS.extClass rfl).trans
    (congrArg (moduleCohomologyComp rfl (extToCohomology y)) (moduleExt.toAdditive_extClass hS))

/-- In degree zero the comparison evaluates a map at the constant function one. -/
theorem extToCohomology_mk₀ (f : unitModule E M ⟶ B) :
    moduleCohomologyZero B (extToCohomology (Ext.mk₀ f)) =
      f.val.app (op ⊤) (1 : HolomorphicFunction E (⊤ : Opens M)) := by
  have h₁ : extToCohomology (Ext.mk₀ f) = moduleCohomologyMap 0 f (moduleCohomologyOne E M) :=
    congrArg (moduleCohomologyComp (zero_add 0) (moduleCohomologyOne E M))
      (moduleExt.toAdditive_mk₀ f)
  refine (congrArg _ h₁).trans ((moduleCohomologyZero_naturality f _).trans ?_)
  rw [moduleCohomologyOne,AddEquiv.apply_symm_apply]

/-- Maps from the structure sheaf are global sections. -/
private def unitHomEquivTop (B : SheafOfModules.{0} (holomorphicStructureSheaf E M)) :
    (unitModule E M ⟶ B) ≃ HolomorphicModule.onOpen B (⊤ : Opens M) :=
  B.unitHomEquiv.trans
    { toFun := fun s ↦ s.val (op ⊤)
      invFun := fun b ↦ PresheafOfModules.sectionsMk
        (fun U ↦ B.val.map (homOfLE (show unop U ≤ (⊤ : Opens M) from le_top)).op b)
        fun _ _ f ↦ (PresheafOfModules.map_comp_apply B.val _ f b).symm
      left_inv := fun s ↦ PresheafOfModules.sections_ext _ _ fun _ ↦
        PresheafOfModules.sections_property s _
      right_inv := fun b ↦ HolomorphicModule.restrict_self B b }

theorem bijective_extToCohomology_zero :
    Function.Bijective (extToCohomology : moduleExt (unitModule E M) B 0 →+ moduleCohomology B 0) := by
  let ev := unitHomEquivTop B
  have h : ∀ y : moduleExt (unitModule E M) B 0,
      moduleCohomologyZero B (extToCohomology y) = ev (Ext.homEquiv₀ y) := by
    intro y
    obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    rw [show Ext.homEquiv₀ (Ext.mk₀ f) = f from Ext.homEquiv₀.apply_symm_apply f]
    exact extToCohomology_mk₀ f
  have hb : Function.Bijective (moduleCohomologyZero B ∘ extToCohomology) := by
    rw [show moduleCohomologyZero B ∘ extToCohomology = ev ∘ Ext.homEquiv₀ from funext h]
    exact ev.bijective.comp Ext.homEquiv₀.bijective
  exact (Function.Bijective.of_comp_iff' (moduleCohomologyZero B).bijective _).mp hb

/-- The comparison is bijective in every degree. -/
theorem bijective_extToCohomology (q : ℕ) :
    ∀ B : SheafOfModules.{0} (holomorphicStructureSheaf E M),
      Function.Bijective (extToCohomology : moduleExt (unitModule E M) B q →+ _) := by
  induction q with
  | zero => exact fun B ↦ bijective_extToCohomology_zero
  | succ q ih =>
    intro B
    let S := ANNS.ChapterII.Underlying.sequence B
    have hS : S.ShortExact := ANNS.ChapterII.Underlying.short B
    have hI : Subsingleton (moduleCohomology S.X₂ (q + 1)) :=
      subsingleton_moduleCohomology_of_injective S.X₂ q
    refine AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact
      ((Ext.mk₀ S.g).postcomp (unitModule E M) (add_zero q))
      (hS.extClass.postcomp (unitModule E M) rfl)
      (moduleCohomologyMap q S.g).toAddMonoidHom (moduleCohomologyδ hS q).toAddMonoidHom
      extToCohomology extToCohomology extToCohomology
      (AddMonoidHom.ext fun y ↦ (extToCohomology_map S.g y).symm)
      (AddMonoidHom.ext fun y ↦ (extToCohomology_δ hS y).symm)
      ?_ (moduleCohomologyMap_exact_δ hS q) (ih _).surjective (ih _) ?_ ?_
    · intro z
      refine ⟨Ext.covariant_sequence_exact₃ _ hS z rfl,?_⟩
      rintro ⟨u,rfl⟩
      change (u.comp (Ext.mk₀ S.g) (add_zero q)).comp hS.extClass rfl = 0
      rw [Ext.comp_assoc_of_second_deg_zero,hS.comp_extClass,Ext.comp_zero]
    · exact fun y ↦ Ext.covariant_sequence_exact₁ _ hS y (Ext.eq_zero_of_injective _) rfl
    · exact fun x ↦ (moduleCohomologyδ_exact hS q x).mp (hI.elim _ _)

variable (B) in
/-- Extensions of the structure sheaf by `B` are the cohomology of `B`. -/
def moduleExtEquiv (q : ℕ) : moduleExt (unitModule E M) B q ≃+ moduleCohomology B q :=
  AddEquiv.ofBijective extToCohomology (bijective_extToCohomology q B)

theorem extToCohomology_one :
    extToCohomology (Ext.mk₀ (𝟙 (unitModule E M))) = moduleCohomologyOne E M :=
  (moduleCohomologyZero (unitModule E M)).injective ((extToCohomology_mk₀ _).trans
    ((moduleCohomologyZero (unitModule E M)).apply_symm_apply _).symm)

/-- Composition with a map of modules is the induced map. -/
theorem moduleCohomologyComp_mk₀ (h : p + q = n) (x : moduleCohomology A p) (z : moduleExt A B q)
    (g : B ⟶ C) : moduleCohomologyComp h x
      (moduleExt.toAdditive (z.comp (Ext.mk₀ g) (add_zero q))) =
      moduleCohomologyMap n g (moduleCohomologyComp h x z.toAdditive) := by
  rw [moduleExt.toAdditive_comp,← moduleCohomologyComp_assoc x _ _ h (add_zero n) (add_zero q) h,
    moduleExt.toAdditive_mk₀]
  rfl

/-- Composition of an induced map with an extension. -/
theorem moduleCohomologyComp_map (h : p + q = n) (x : moduleCohomology A p) (f : A ⟶ B)
    (z : moduleExt B C q) : moduleCohomologyComp h (moduleCohomologyMap p f x) z.toAdditive =
      moduleCohomologyComp h x (moduleExt.toAdditive ((Ext.mk₀ f).comp z (zero_add q))) := by
  rw [moduleExt.toAdditive_comp,← moduleCohomologyComp_assoc x _ _ (add_zero p) h (zero_add q) h,
    moduleExt.toAdditive_mk₀]
  rfl

theorem exists_extToCohomology (y : moduleCohomology B q) :
    ∃ z : moduleExt (unitModule E M) B q, extToCohomology z = y :=
  (bijective_extToCohomology q B).surjective y

/-- Composition with an extension class is the connecting map. -/
theorem moduleCohomologyComp_extClass
    {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M))}
    (hS : S.ShortExact) (h : p + q = n) (x : moduleCohomology A p) (z : moduleExt A S.X₃ q) :
    moduleCohomologyComp (show p + (q + 1) = n + 1 by omega) x
      (moduleExt.toAdditive (z.comp hS.extClass rfl)) =
        moduleCohomologyδ hS n (moduleCohomologyComp h x z.toAdditive) := by
  rw [moduleExt.toAdditive_comp,← moduleCohomologyComp_assoc x _ _ h rfl rfl (by omega),
    moduleExt.toAdditive_extClass]
  rfl

end ComplexGeometry
