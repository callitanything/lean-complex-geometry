/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Complex/StructureSheaf/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

-- Supplies ring limits for `Presheaf.isSheaf_iff_isSheaf_forget` below.
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.Geometry.Manifold.Complex
-- Supplies module limits for `Presheaf.isSheaf_iff_isSheaf_forget` below.
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.Geometry.Manifold.Sheaf.ContMDiff
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Complex.Chart
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.ContMDiff.Analytic
import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
-- Supplies `exists_germ_eq` for stalks of ring-valued presheaves.
import Mathlib.Algebra.Category.Ring.FilteredColimits

/-!
# The holomorphic structure sheaf

The holomorphic structure sheaf of a complex manifold assigns to an open set `U` the ring
of complex analytic maps `U → ℂ`. Its sections are Mathlib's `ContMDiffMap` at regularity
`ω`, so their pointwise ring and complex vector space structures are reused directly.
On a complex curve, these sections are precisely the manifold-differentiable functions.

On a compact connected complex manifold, the constant-section map is an algebra
isomorphism `ℂ ≃ₐ[ℂ] H⁰(X, 𝒪)`. The inverse is evaluation at any point, independently of
which point is chosen. In particular, the space of global sections has dimension one.

The function coercions and algebra instance use the bundled analytic-map representation.
Pointwise computation is provided by section evaluation lemmas, and restriction along inclusions of
open sets is bundled as the `ℂ`-algebra homomorphism `restrictAlgHom`.
The module sheaf uses the original bundled analytic maps on manifolds in arbitrary universes.
For a manifold in universe zero, forgetting its module structure gives the same underlying
presheaf of functions as the holomorphic ring sheaf.
Evaluation of germs gives a surjective ring homomorphism from each stalk to `ℂ`.
Point evaluation on sections and global sections is bundled as `sectionEvalAlgHom` and
`evalTopAlgHom`, compatible with stalk evaluation via `eval_comp_germ`. On normed spaces,
`ofAnalyticOnNhd` constructs sections from ambient analytic functions. Extension by zero
(`extend`) agrees with a section on its domain and remains analytic there (`analyticOnNhd_extend`).
Holomorphic maps induce morphisms to the pushed-forward structure sheaf by precomposition,
and pull back holomorphic germs (`stalkPrecomp`), functorially and preserving their values;
`precompTop` is the precomposition on global holomorphic functions.
The same precomposition is a morphism of presheaves of complex vector spaces
(`holomorphicStructureSheafModules.homOfContMDiff`), an isomorphism when the map has a holomorphic
inverse (`holomorphicStructureSheafModules.isIso_homOfContMDiff`); this is how the Čech cohomology
of the structure sheaf is compared along biholomorphisms.

The ring-sheaf construction follows `smoothSheafCommRing` in
`Mathlib/Geometry/Manifold/Sheaf/Smooth.lean` by Heather Macbeth and Adam Topaz, using
`StructureGroupoid.LocalInvariantProp.sheaf` at analytic rather than smooth regularity.
The module sheaf uses `TauCeti.contMDiffLocalPredicate` with independent source and target
universes, on the same original bundled analytic maps.
The stalk evaluation and precomposition constructions follow `smoothSheafCommRing.evalHom`
and `ContMDiff.smoothSheafCommRingHom` in the same file.
The global-sections computation uses Mathlib's
`MDifferentiable.exists_eq_const_of_compactSpace` (the maximum principle).
For the classical structure sheaf and its global sections, see Otto Forster,
*Lectures on Riemann Surfaces*, §§1, 6.
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

section RingSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X]

/-- The holomorphic structure sheaf of a complex manifold, as a sheaf of commutative rings.
Its sections on `U` are the complex analytic maps `U → ℂ`. -/
def holomorphicStructureSheaf : TopCat.Sheaf CommRingCat (TopCat.of X) where
  obj :=
    { obj := fun U ↦ CommRingCat.of C^ω⟮I, (unop U : Opens X); ℂ⟯
      map := fun h ↦ CommRingCat.ofHom <|
        ContMDiffMap.restrictRingHom I 𝓘(ℂ) ℂ (leOfHom h.unop)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  property := by
    rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommRingCat)]
    exact ((contDiffWithinAt_localInvariantProp (I := I) (I' := 𝓘(ℂ)) ω).sheaf X ℂ).property

namespace holomorphicStructureSheaf

-- Keep a named function so simp indexes section evaluation uniformly.
/-- The function underlying a section of the structure sheaf. -/
def toFun (U : (Opens (TopCat.of X))ᵒᵖ) :
    (holomorphicStructureSheaf I X).obj.obj U → ↥(unop U) → ℂ :=
  (DFunLike.coe : C^ω⟮I, (unop U : Opens X); ℂ⟯ → ↥(unop U) → ℂ)

instance (U : (Opens (TopCat.of X))ᵒᵖ) :
    CoeFun ((holomorphicStructureSheaf I X).obj.obj U) (fun _ ↦ ↥(unop U) → ℂ) where
  coe := toFun I X U

instance (U : (Opens (TopCat.of X))ᵒᵖ) :
    Algebra ℂ ((holomorphicStructureSheaf I X).obj.obj U) :=
  inferInstanceAs (Algebra ℂ C^ω⟮I, (unop U : Opens X); ℂ⟯)

variable {I X}

/-- Sections of the structure sheaf are equal if they agree at every point. -/
@[ext]
theorem ext {U : (Opens (TopCat.of X))ᵒᵖ}
    {f g : (holomorphicStructureSheaf I X).obj.obj U} (h : ∀ x, f x = g x) : f = g :=
  ContMDiffMap.ext h

/-- A section of the structure sheaf is complex analytic on its domain. -/
theorem contMDiff {U : (Opens (TopCat.of X))ᵒᵖ}
    (f : (holomorphicStructureSheaf I X).obj.obj U) : ContMDiff I 𝓘(ℂ) ω f := f.property

@[simp]
theorem algebraMap_apply (U : (Opens (TopCat.of X))ᵒᵖ) (c : ℂ) (x : ↥(unop U)) :
    algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj U) c x = c := (rfl)

open CategoryTheory.Limits

variable (I X)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℂ E' H'}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y]

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℂ E'' H''}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace H'' Z]

end holomorphicStructureSheaf

end RingSheaf

namespace holomorphicStructureSheaf

section Evaluation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X]

end Evaluation

end holomorphicStructureSheaf

section ModuleSheaf

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type u) [TopologicalSpace X] [ChartedSpace H X]

/-- The sheaf of complex analytic functions `U → ℂ`, bundled as `C^ω` maps.
For a manifold in universe zero, its underlying presheaf agrees with the ring sheaf
`holomorphicStructureSheaf` (`holomorphicStructureSheafModules.forget_eq`). -/
def holomorphicStructureSheafModules : TopCat.Sheaf (ModuleCat.{u} ℂ) (TopCat.of X) where
  obj :=
    { obj := fun U ↦ ModuleCat.of ℂ C^ω⟮I, (unop U : Opens X); ℂ⟯
      map := fun h ↦ ModuleCat.ofHom
        { toFun := ContMDiffMap.restrictRingHom I 𝓘(ℂ) ℂ (leOfHom h.unop)
          map_add' := fun f g ↦ map_add _ f g
          map_smul' := fun _ _ ↦ rfl }
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  property := by
    rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget (ModuleCat.{u} ℂ))]
    exact (TopCat.subsheafToTypes (contMDiffLocalPredicate I 𝓘(ℂ) ω X ℂ)).property

namespace holomorphicStructureSheafModules

/-- The function underlying a section of the holomorphic module sheaf. -/
def toFun (U : (Opens (TopCat.of X))ᵒᵖ) :
    (holomorphicStructureSheafModules I X).obj.obj U → ↥(unop U) → ℂ :=
  (DFunLike.coe : C^ω⟮I, (unop U : Opens X); ℂ⟯ → ↥(unop U) → ℂ)

instance holomorphicModuleSectionsCoeFun (U : (Opens (TopCat.of X))ᵒᵖ) :
    CoeFun ((holomorphicStructureSheafModules I X).obj.obj U) (fun _ ↦ ↥(unop U) → ℂ) where
  coe := toFun I X U

variable {I X}

/-- A section of the module sheaf is complex analytic on its domain. -/
theorem contMDiff {U : (Opens (TopCat.of X))ᵒᵖ}
    (f : (holomorphicStructureSheafModules I X).obj.obj U) : ContMDiff I 𝓘(ℂ) ω f :=
  -- The module object is defined with carrier `C^ω⟮I, U; ℂ⟯`. Select that bundled-map type
  -- to apply its regularity field before elaborating the module-section function coercion.
  (show C^ω⟮I, (unop U : Opens X); ℂ⟯ from f).contMDiff

/-- Complex analytic functions give sections of the module sheaf for any complex model. -/
def ofContMDiff {U : Opens X} (f : U → ℂ) (hf : ContMDiff I 𝓘(ℂ) ω f) :
    (holomorphicStructureSheafModules I X).obj.obj (op (α := Opens X) U) :=
  ⟨f, hf⟩

@[simp]
theorem ofContMDiff_apply {U : Opens X} (f : U → ℂ)
    (hf : ContMDiff I 𝓘(ℂ) ω f) (x : U) :
    ofContMDiff f hf x = f x := by
  unfold ofContMDiff toFun
  rfl

@[simp]
theorem add_apply {U : (Opens (TopCat.of X))ᵒᵖ}
    (f g : (holomorphicStructureSheafModules I X).obj.obj U) (x : ↥(unop U)) :
    (f + g) x = f x + g x := by
  unfold toFun
  rfl

@[simp]
theorem neg_apply {U : (Opens (TopCat.of X))ᵒᵖ}
    (f : (holomorphicStructureSheafModules I X).obj.obj U) (x : ↥(unop U)) :
    (-f) x = -f x := by
  unfold toFun
  rfl

@[simp]
theorem sub_apply {U : (Opens (TopCat.of X))ᵒᵖ}
    (f g : (holomorphicStructureSheafModules I X).obj.obj U) (x : ↥(unop U)) :
    (f - g) x = f x - g x := by
  unfold toFun
  rfl

@[simp]
theorem smul_apply {U : (Opens (TopCat.of X))ᵒᵖ} (c : ℂ)
    (f : (holomorphicStructureSheafModules I X).obj.obj U) (x : ↥(unop U)) :
    (c • f) x = c • f x := by
  unfold toFun
  rfl

/-- Sections of the module sheaf are equal if they agree at every point. -/
@[ext]
theorem ext {U : (Opens (TopCat.of X))ᵒᵖ}
    {f g : (holomorphicStructureSheafModules I X).obj.obj U}
    (h : ∀ x, f x = g x) : f = g := ContMDiffMap.ext h

variable (I X)

@[simp]
theorem map_apply {U V : (Opens (TopCat.of X))ᵒᵖ} (h : U ⟶ V)
    (f : (holomorphicStructureSheafModules I X).obj.obj U) (x : ↥(unop V)) :
    (holomorphicStructureSheafModules I X).obj.map h f x =
      f (Opens.inclusion (leOfHom h.unop) x) := (rfl)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℂ E' H'}
  {Y : Type u} [TopologicalSpace Y] [ChartedSpace H' Y]

/-- Precomposition by a complex analytic map `f`, on the complex vector spaces of holomorphic
sections over an open set `U` and over its inverse image, by composition of the original
analytic maps. -/
def precompLinearMap (f : X → Y) (hf : ContMDiff I J ω f) (U : (Opens Y)ᵒᵖ) :
    (holomorphicStructureSheafModules J Y).obj.obj U →ₗ[ℂ]
      (holomorphicStructureSheafModules I X).obj.obj
        (op (α := Opens X) ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj (unop U))) where
  toFun := fun g ↦ ofContMDiff (fun x ↦ g ⟨f x.val, x.property⟩) (by
    apply (contMDiff g).comp (I' := J)
    exact (TauCeti.ContMDiff.subtypeVal_comp_iff (unop U) _).mp
      (hf.comp contMDiff_subtypeVal))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem precompLinearMap_apply (f : X → Y) (hf : ContMDiff I J ω f) (U : (Opens Y)ᵒᵖ)
    (g : (holomorphicStructureSheafModules J Y).obj.obj U)
    (x : ↥((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj (unop U))) :
    precompLinearMap I X f hf U g x = g ⟨f x.val, x.property⟩ := by
  unfold precompLinearMap toFun ofContMDiff
  rfl

/-- A complex analytic map `f` induces a morphism `𝒪_Y ⟶ f_*𝒪_X` of presheaves of complex vector
spaces by precomposition. On a universe-zero manifold it is the linear counterpart of
`holomorphicStructureSheaf.homOfContMDiff`. -/
def homOfContMDiff (f : X → Y) (hf : ContMDiff I J ω f) :
    (holomorphicStructureSheafModules J Y).obj ⟶
      (TopCat.Presheaf.pushforward (ModuleCat.{u} ℂ) (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        (holomorphicStructureSheafModules I X).obj where
  app U := ModuleCat.ofHom (precompLinearMap I X f hf U)
  naturality _ _ _ := rfl

@[simp]
theorem homOfContMDiff_app (f : X → Y) (hf : ContMDiff I J ω f) (U : (Opens Y)ᵒᵖ) :
    (homOfContMDiff I X f hf).app U = ModuleCat.ofHom (precompLinearMap I X f hf U) :=
  (rfl)

/-- Precomposition by a complex analytic map `f` with a complex analytic inverse `g` is bijective
on sections: a holomorphic function `h` on `f ⁻¹' U` is the pullback of the holomorphic function
`y ↦ h (g y)` on `U`, and only of it. -/
theorem precompLinearMap_bijective (f : X → Y) (hf : ContMDiff I J ω f) (g : Y → X)
    (hg : ContMDiff J I ω g) (hgf : Function.LeftInverse g f) (hfg : Function.RightInverse g f)
    (U : (Opens Y)ᵒᵖ) : Function.Bijective (precompLinearMap I X f hf U) := by
  -- `g` maps `U` into its inverse image under `f`.
  let k : ↥(unop U) → ↥((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj (unop U)) :=
    fun y ↦ ⟨g y.val, ((hfg y.val).symm ▸ y.property : f (g y.val) ∈ unop U)⟩
  have hk : ContMDiff J I ω k := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact hg.comp contMDiff_subtypeVal
  have hfk (y : ↥(unop U)) : (⟨f (k y).val, (k y).property⟩ : ↥(unop U)) = y := Subtype.ext
      (hfg y.val)
  refine ⟨fun h₁ h₂ h ↦ ext fun y ↦ ?_, fun h ↦ ⟨ofContMDiff (fun y ↦ h (k y))
    ((contMDiff h).comp hk), ext fun x ↦ ?_⟩⟩
  · simpa only [precompLinearMap_apply, hfk] using congr($h (k y))
  · rw [precompLinearMap_apply, ofContMDiff_apply]
    exact congrArg h (Subtype.ext (hgf x.val))

/-- Precomposition by a complex analytic map `f` with a complex analytic inverse `g` identifies
`𝒪_Y` with `f_*𝒪_X`. -/
theorem isIso_homOfContMDiff (f : X → Y) (hf : ContMDiff I J ω f) (g : Y → X)
    (hg : ContMDiff J I ω g) (hgf : Function.LeftInverse g f) (hfg : Function.RightInverse g f) :
    IsIso (homOfContMDiff I X f hf) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun U ↦ ?_
  rw [homOfContMDiff_app, ConcreteCategory.isIso_iff_bijective]
  exact precompLinearMap_bijective I X f hf g hg hgf hfg U

end holomorphicStructureSheafModules

end ModuleSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X]

namespace holomorphicStructureSheafModules

/-- Ring sections and module sections have the same complex vector space structure. -/
def sectionsLinearEquiv (U : (Opens (TopCat.of X))ᵒᵖ) :
    (holomorphicStructureSheafModules I X).obj.obj U ≃ₗ[ℂ]
      (holomorphicStructureSheaf I X).obj.obj U :=
  LinearEquiv.refl ℂ _

end holomorphicStructureSheafModules

namespace holomorphicStructureSheaf

variable [I.Boundaryless] [IsManifold I 1 X] [CompactSpace X] [PreconnectedSpace X]
  [Nonempty X]

/-- On a nonempty compact connected complex manifold, every global holomorphic section
is a unique constant section. -/
theorem algebraMap_bijective :
    Function.Bijective (algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj (op ⊤))) := by
  constructor
  · intro c d h
    simpa only [algebraMap_apply] using
      congrArg (fun f ↦ f ⟨Classical.arbitrary X, trivial⟩) h
  · intro f
    have hf : ContMDiff I 𝓘(ℂ) ω (fun x : X ↦ f ⟨x, trivial⟩) := by
      apply (contMDiff f).comp (I' := I)
      apply (TauCeti.ContMDiff.subtypeVal_comp_iff (I := I) (I' := I) ⊤ _).mp
      exact contMDiff_id
    obtain ⟨c, hc⟩ := (hf.mdifferentiable (by simp)).exists_eq_const_of_compactSpace
    refine ⟨c, holomorphicStructureSheaf.ext fun x ↦ ?_⟩
    rw [algebraMap_apply]
    exact (congrFun hc x).symm

/-- Constants identify the global sections of the holomorphic structure sheaf with `ℂ`. -/
def globalSectionsEquiv :
    ℂ ≃ₐ[ℂ] ((holomorphicStructureSheaf I X).obj.obj (op ⊤)) :=
  AlgEquiv.ofBijective (Algebra.ofId ℂ _) (algebraMap_bijective I X)

/-- The space of global holomorphic sections on a nonempty compact connected complex
manifold is one-dimensional over `ℂ`. -/
@[simp]
theorem finrank_globalSections :
    Module.finrank ℂ ((holomorphicStructureSheaf I X).obj.obj (op ⊤)) = 1 := by
  rw [← (globalSectionsEquiv I X).toLinearEquiv.finrank_eq]
  exact Module.finrank_self ℂ

end holomorphicStructureSheaf

namespace holomorphicStructureSheafModules

variable [I.Boundaryless] [IsManifold I 1 X] [CompactSpace X] [PreconnectedSpace X]
  [Nonempty X]

/-- The module sheaf's global sections on a nonempty compact connected complex manifold
form a one-dimensional complex vector space. -/
@[simp]
theorem finrank_globalSections :
    Module.finrank ℂ
      ((holomorphicStructureSheafModules I X).obj.obj (op (α := Opens X) ⊤)) = 1 := by
  rw [(sectionsLinearEquiv I X (op (α := Opens X) ⊤)).finrank_eq]
  exact holomorphicStructureSheaf.finrank_globalSections I X

end holomorphicStructureSheafModules

end TauCeti
