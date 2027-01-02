module

public import ComplexGeometry.Sheaf.Cohomology.Scalar.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Geometry.Manifold.StructureGroupoid
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset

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

/-- An isomorphism that respects the complex scalars preserves the Euler characteristic. -/
theorem Compatible.eulerChar_eq (h : Compatible a b f) [IsIso f] : a.eulerChar = b.eulerChar := by
  refine congrArg finsum (funext fun q ↦ congrArg (fun k : ℕ ↦ (-1 : ℤ) ^ q * k) ?_)
  refine (LinearEquiv.ofBijective (h.map q) ?_).finrank_eq
  refine Function.bijective_iff_has_inverse.mpr ⟨Sheaf.H.map (inv f) q, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (Sheaf.H.map_comp_apply f (inv f) x).symm.trans
      ((congrArg (fun g ↦ Sheaf.H.map g q x) (IsIso.hom_inv_id f)).trans (Sheaf.H.map_id_apply x))
  · exact (Sheaf.H.map_comp_apply (inv f) f x).symm.trans
      ((congrArg (fun g ↦ Sheaf.H.map g q x) (IsIso.inv_hom_id f)).trans (Sheaf.H.map_id_apply x))

end ComplexGeometry.SheafScalars
