module

public import ComplexGeometry.Sheaf.Cohomology.Scalar.Maps
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Exact.Basic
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
# The long exact sequence with constant scalars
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
  {S : ShortComplex (Sheaf J AddCommGrpCat.{0})}
  {a : SheafScalars S.X₁} {b : SheafScalars S.X₂} {c : SheafScalars S.X₃}
  (h : S.ShortExact) (hf : Compatible a b S.f) (hg : Compatible b c S.g)

/-- The scalar action on the ends of the short exact sequence commutes
with the boundary by naturality for its three endomorphisms. -/
def connecting (h : S.ShortExact) (hf : Compatible a b S.f) (hg : Compatible b c S.g)
    (q : ℕ) : c.H q →ₗ[ℂ] a.H (q+1) where
  toFun := Sheaf.H.δ h q (q+1) rfl
  map_add' := (Sheaf.H.δ h q (q+1) rfl).map_add
  map_smul' z x := by
    let u : S ⟶ S := ShortComplex.homMk (a.act z) (b.act z) (c.act z) (hf z) (hg z)
    exact Sheaf.H.δ_naturality q (q+1) rfl h h u x

include h in
theorem exact_maps (q : ℕ) : Function.Exact (hf.map q) (hg.map q) :=
  (ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₂' h q)

theorem exact_connecting (q : ℕ) :
    Function.Exact (hg.map q) (connecting h hf hg q) :=
  (ShortComplex.ab_exact_iff_function_exact _).mp
    (Sheaf.H.longSequence_exact₃' h q (q+1) rfl)

theorem connecting_exact (q : ℕ) :
    Function.Exact (connecting h hf hg q) (hf.map (q+1)) :=
  (ShortComplex.ab_exact_iff_function_exact _).mp
    (Sheaf.H.longSequence_exact₁' h q (q+1) rfl)

end ComplexGeometry.SheafScalars
