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
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset

/-!
# Comparing scalar cohomology with a complex vector space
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
  {A : Sheaf J AddCommGrpCat.{0}} (a : SheafScalars A)
  (q : ℕ) {W : Type} [AddCommGroup W] [Module ℂ W]

/-- A comparison on the underlying additive groups is linear if it
intertwines the scalar endomorphisms. -/
def linearEquiv (e : Sheaf.H.{0} A q ≃+ W)
    (he : ∀ (z : ℂ) (v : Sheaf.H.{0} A q), e (Sheaf.H.map (a.act z) q v) = z • e v) :
    a.H q ≃ₗ[ℂ] W where
  toAddEquiv := e
  map_smul' := he

theorem linearEquiv_apply (e : Sheaf.H.{0} A q ≃+ W)
    (he : ∀ (z : ℂ) (v : Sheaf.H.{0} A q), e (Sheaf.H.map (a.act z) q v) = z • e v)
    (x : a.H q) : a.linearEquiv q e he x = e x := rfl

end ComplexGeometry.SheafScalars
