module

public import Mathlib.CategoryTheory.Abelian.Basic
public import ComplexGeometry.Sheaf.Cohomology.Scalar.Maps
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
# The induced action of constant scalars on a kernel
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
  {A B C : Sheaf J AddCommGrpCat.{0}}
  {a : SheafScalars A} {b : SheafScalars B} {c : SheafScalars C}
  {f : A ⟶ B} {g : B ⟶ C}

/-- Scalar multiplication preserves the kernel of a complex-linear map. -/
def Compatible.onKernel (h : Compatible b c g) : SheafScalars (kernel g) where
  act z := kernel.lift g (kernel.ι g ≫ b.act z)
    (by rw [Category.assoc,h z,kernel.condition_assoc,zero_comp])
  add z w := by
    apply (cancel_mono (kernel.ι g)).mp
    simp only [kernel.lift_ι,Preadditive.add_comp,Preadditive.comp_add,b.add]
  mul z w := by
    apply (cancel_mono (kernel.ι g)).mp
    simp only [Category.assoc,kernel.lift_ι,kernel.lift_ι_assoc,b.mul]
  one := by
    apply (cancel_mono (kernel.ι g)).mp
    simp only [kernel.lift_ι,b.one,Category.comp_id,Category.id_comp]

theorem Compatible.kernel_ι (h : Compatible b c g) :
    Compatible h.onKernel b (kernel.ι g) := by
  intro z
  exact kernel.lift_ι _ _ _

theorem Compatible.kernel_lift (h : Compatible b c g) (h' : Compatible a b f)
    (w : f ≫ g = 0) : Compatible a h.onKernel (kernel.lift g f w) := by
  intro z
  apply (cancel_mono (kernel.ι g)).mp
  rw [Category.assoc, kernel.lift_ι, Category.assoc, h.kernel_ι z, ← Category.assoc,
    kernel.lift_ι, h' z]

end ComplexGeometry.SheafScalars
