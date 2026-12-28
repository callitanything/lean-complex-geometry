module

public import ComplexGeometry.Sheaf.Module.Scalar.Basic
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Module.MinimalAxioms
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# Cohomology of holomorphic modules over the complex numbers

The additive group is Mathlib's sheaf cohomology. Endomorphisms given
by constants on all opens act on it by functoriality.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]

variable (A : SheafOfModules.{0} (holomorphicStructureSheaf E M))

/-- Forget the action of the structure sheaf. -/
abbrev additiveSheaf : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of M) :=
  (SheafOfModules.toSheaf _).obj A

/-- The additive map on underlying sheaves. -/
abbrev additiveSheafMap {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
    (f : A ⟶ B) : additiveSheaf A ⟶ additiveSheaf B :=
  (SheafOfModules.toSheaf _).map f

/-- Sheaf cohomology with the module recorded in the type. -/
def moduleCohomology (q : ℕ) : Type := Sheaf.H.{0} (additiveSheaf A) q

variable (q : ℕ)

instance moduleCohomologyGroup : AddCommGroup (moduleCohomology A q) :=
  inferInstanceAs (AddCommGroup (Sheaf.H.{0} (additiveSheaf A) q))

instance moduleCohomologySMul : SMul ℂ (moduleCohomology A q) where
  smul c := Sheaf.H.map (additiveSheafMap (scalarEnd A c)) q

instance moduleCohomologyModule : Module ℂ (moduleCohomology A q) := by
  apply Module.ofMinimalAxioms
  · intro c x y
    exact (Sheaf.H.map (additiveSheafMap (scalarEnd A c)) q).map_add x y
  · intro c d x
    unfold moduleCohomology at *
    change Sheaf.H.map (additiveSheafMap (scalarEnd A (c + d))) q x = _
    simp only [scalarEnd_add, additiveSheafMap, Functor.map_add, Sheaf.H.map_add_apply]
    rfl
  · intro c d x
    unfold moduleCohomology at *
    change Sheaf.H.map (additiveSheafMap (scalarEnd A (c * d))) q x = _
    simp only [scalarEnd_mul, additiveSheafMap, Functor.map_comp, Sheaf.H.map_comp_apply]
    rfl
  · intro x
    unfold moduleCohomology at *
    change Sheaf.H.map (additiveSheafMap (scalarEnd A 1)) q x = x
    rw [scalarEnd_one]
    change Sheaf.H.map ((SheafOfModules.toSheaf _).map (𝟙 A)) q x = x
    rw [(SheafOfModules.toSheaf _).map_id]
    exact Sheaf.H.map_id_apply x

variable {A} {B C : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

/-- Induced map in cohomology with complex coefficients. -/
def moduleCohomologyMap (f : A ⟶ B) :
    moduleCohomology A q →ₗ[ℂ] moduleCohomology B q where
  toFun := Sheaf.H.map (additiveSheafMap f) q
  map_add' := by
    intro x y
    exact (Sheaf.H.map (additiveSheafMap f) q).map_add x y
  map_smul' := by
    intro c x
    unfold moduleCohomology at *
    change Sheaf.H.map (additiveSheafMap f) q (Sheaf.H.map (additiveSheafMap (scalarEnd A c)) q x) =
      Sheaf.H.map (additiveSheafMap (scalarEnd B c)) q (Sheaf.H.map (additiveSheafMap f) q x)
    have h := congrArg (fun k ↦ Sheaf.H.map (additiveSheafMap k) q x)
      (scalarEnd_naturality f c)
    simpa only [additiveSheafMap, Functor.map_comp, Sheaf.H.map_comp_apply] using h

theorem moduleCohomologyMap_id (x : moduleCohomology A q) :
    moduleCohomologyMap q (𝟙 A) x = x := by
  unfold moduleCohomology at *
  change Sheaf.H.map (additiveSheafMap (𝟙 A)) q x = x
  change Sheaf.H.map ((SheafOfModules.toSheaf _).map (𝟙 A)) q x = x
  rw [(SheafOfModules.toSheaf _).map_id]
  exact Sheaf.H.map_id_apply x

theorem moduleCohomologyMap_comp (f : A ⟶ B) (g : B ⟶ C) (x : moduleCohomology A q) :
    moduleCohomologyMap q (f ≫ g) x = moduleCohomologyMap q g (moduleCohomologyMap q f x) := by
  unfold moduleCohomology at *
  change Sheaf.H.map (additiveSheafMap (f ≫ g)) q x =
    Sheaf.H.map (additiveSheafMap g) q (Sheaf.H.map (additiveSheafMap f) q x)
  simpa only [additiveSheafMap, Functor.map_comp] using Sheaf.H.map_comp_apply (additiveSheafMap f) (additiveSheafMap g) x

theorem moduleCohomologyMap_add (f g : A ⟶ B) :
    moduleCohomologyMap q (f + g) = moduleCohomologyMap q f + moduleCohomologyMap q g := by
  ext x
  unfold moduleCohomology at *
  change Sheaf.H.map (additiveSheafMap (f + g)) q x =
    Sheaf.H.map (additiveSheafMap f) q x + Sheaf.H.map (additiveSheafMap g) q x
  simpa only [additiveSheafMap, Functor.map_add] using Sheaf.H.map_add_apply (additiveSheafMap f) (additiveSheafMap g) x

/-- Isomorphic sheaves have linearly equivalent cohomology groups. -/
def moduleCohomologyEquiv (e : A ≅ B) :
    moduleCohomology A q ≃ₗ[ℂ] moduleCohomology B q where
  toLinearMap := moduleCohomologyMap q e.hom
  invFun := moduleCohomologyMap q e.inv
  left_inv := by
    intro x
    change moduleCohomologyMap q e.inv (moduleCohomologyMap q e.hom x) = x
    rw [← moduleCohomologyMap_comp, e.hom_inv_id, moduleCohomologyMap_id]
  right_inv := by
    intro x
    change moduleCohomologyMap q e.hom (moduleCohomologyMap q e.inv x) = x
    rw [← moduleCohomologyMap_comp, e.inv_hom_id, moduleCohomologyMap_id]

end ComplexGeometry
