module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.MinimalAxioms
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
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
public import ComplexGeometry.Sheaf.Cohomology.Basic

/-!
# Complex scalars on additive sheaf cohomology
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Module

/-- Scalar endomorphisms of an additive sheaf. Commuting with these
requires only complex linearity, as for the holomorphic differential. -/
structure SheafScalars {I : Type} [Category.{0} I] {J : GrothendieckTopology I}
    (A : Sheaf J AddCommGrpCat.{0}) where
  act : ℂ → (A ⟶ A)
  add : ∀ c d, act (c + d) = act c + act d
  mul : ∀ c d, act (c * d) = act d ≫ act c
  one : act 1 = 𝟙 A

namespace SheafScalars

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {I : Type} [Category.{0} I] {J : GrothendieckTopology I}
  {A B C : Sheaf J AddCommGrpCat.{0}}
  [HasSheafify J AddCommGrpCat.{0}]
  [CategoryTheory.HasExt.{0} (Sheaf J AddCommGrpCat.{0})]

/-- Cohomology with its complex action recorded in the type. -/
def H (_a : SheafScalars A) (q : ℕ) : Type := Sheaf.H.{0} A q

variable (a : SheafScalars A) (q : ℕ)

instance hGroup : AddCommGroup (a.H q) :=
  inferInstanceAs (AddCommGroup (Sheaf.H.{0} A q))

instance hSMul : SMul ℂ (a.H q) where
  smul c := Sheaf.H.map (a.act c) q

instance hModule : Module ℂ (a.H q) := by
  apply Module.ofMinimalAxioms
  · intro c x y
    exact (Sheaf.H.map (a.act c) q).map_add x y
  · intro c d x
    unfold H at x
    change Sheaf.H.map (a.act (c + d)) q x = _
    rw [a.add]
    exact Sheaf.H.map_add_apply (a.act c) (a.act d) x
  · intro c d x
    unfold H at x
    change Sheaf.H.map (a.act (c * d)) q x = _
    rw [a.mul]
    exact Sheaf.H.map_comp_apply (a.act d) (a.act c) x
  · intro x
    unfold H at x
    change Sheaf.H.map (a.act 1) q x = _
    rw [a.one]
    exact Sheaf.H.map_id_apply x

theorem smul_apply (c : ℂ) (x : a.H q) :
    c • x = Sheaf.H.map (a.act c) q x := rfl

/-- Alternating dimension, used when only finitely many groups are
nonzero and all of them are finite dimensional. -/
def eulerChar : ℤ := ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * finrank ℂ (a.H n)

end SheafScalars

end ComplexGeometry
