module

public import ComplexGeometry.Sheaf.Cohomology.Scalar.Basic

/-!
# Complex linear maps on sheaf cohomology
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.SheafScalars

open CategoryTheory CategoryTheory.Limits Opposite Module

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {I : Type} [Category.{0} I] {J : GrothendieckTopology I}
  [HasSheafify J AddCommGrpCat.{0}]
  [CategoryTheory.HasExt.{0} (Sheaf J AddCommGrpCat.{0})]
  {A B C : Sheaf J AddCommGrpCat.{0}}
  (a : SheafScalars A) (b : SheafScalars B) (f : A ⟶ B)

/-- Compatibility with an action of the constant scalars. -/
def Compatible : Prop := ∀ z, a.act z ≫ f = f ≫ b.act z

variable {a b f}

/-- The induced linear map in any degree. -/
def Compatible.map (h : Compatible a b f) (q : ℕ) :
    a.H q →ₗ[ℂ] b.H q where
  toFun := Sheaf.H.map f q
  map_add' x y := (Sheaf.H.map f q).map_add x y
  map_smul' z x := by
    unfold H at x
    change Sheaf.H.map f q (Sheaf.H.map (a.act z) q x) =
      Sheaf.H.map (b.act z) q (Sheaf.H.map f q x)
    rw [← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, h z]

theorem Compatible.map_apply (h : Compatible a b f) (q : ℕ) (x : a.H q) :
    h.map q x = Sheaf.H.map f q x := rfl

omit [HasSheafify J AddCommGrpCat] [HasExt (Sheaf J AddCommGrpCat)] in
theorem Compatible.comp {c : SheafScalars C} {g : B ⟶ C} (hg : Compatible b c g)
    (hf : Compatible a b f) : Compatible a c (f ≫ g) := by
  intro z
  rw [← Category.assoc, hf z, Category.assoc, hg z, Category.assoc]

end ComplexGeometry.SheafScalars
