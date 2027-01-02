module

public import ComplexGeometry.Sheaf.Cohomology.Scalar.Maps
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
# Left exactness of cohomology in degree zero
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
  {A B : Sheaf J AddCommGrpCat.{0}}
  {a : SheafScalars A} {b : SheafScalars B} {f : A ⟶ B}

theorem Compatible.injective_zero (hf : Compatible a b f) [Mono f] :
    Function.Injective (hf.map 0) := by
  intro x y h
  unfold H at x y
  change Sheaf.H.map f 0 x = Sheaf.H.map f 0 y at h
  have he := congrArg Abelian.Ext.addEquiv₀ h
  rw [Sheaf.H.addEquiv₀_map, Sheaf.H.addEquiv₀_map, cancel_mono] at he
  exact Abelian.Ext.addEquiv₀.injective he

end ComplexGeometry.SheafScalars
