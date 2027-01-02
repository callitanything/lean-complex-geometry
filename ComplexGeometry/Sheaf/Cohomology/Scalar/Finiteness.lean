module

import ComplexGeometry.Sheaf.Cohomology.Scalar.Connecting
public import Mathlib.RingTheory.Finiteness.Finsupp
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import ComplexGeometry.Sheaf.Cohomology.Scalar.Maps
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset

/-!
# Finiteness for scalar cohomology of a quotient or an extension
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
  {A : Sheaf J AddCommGrpCat.{0}}

/-- Finite dimensional cohomology with only finitely many nonzero degrees. -/
structure FiniteCohomology (a : SheafScalars A) : Prop where
  finite : ∀ q, FiniteDimensional ℂ (a.H q)
  bounded : ∀ᶠ q in atTop, Subsingleton (a.H q)

private theorem finite_exact {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {f : M →ₗ[ℂ] N} {g : N →ₗ[ℂ] P} (he : Function.Exact f g)
    [FiniteDimensional ℂ M] [FiniteDimensional ℂ P] : FiniteDimensional ℂ N :=
  Module.Finite.of_exact he.linearMap_rangeRestrict g.surjective_rangeRestrict

private theorem subsingleton_exact {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {f : M →ₗ[ℂ] N} {g : N →ₗ[ℂ] P} (he : Function.Exact f g)
    [Subsingleton M] [Subsingleton P] : Subsingleton N := by
  have hz (v : N) : v = 0 := by
    obtain ⟨x,rfl⟩ := (he v).mp (Subsingleton.elim _ _)
    rw [Subsingleton.elim x 0, map_zero]
  exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

variable {S : ShortComplex (Sheaf J AddCommGrpCat.{0})}
  {a : SheafScalars S.X₁} {b : SheafScalars S.X₂} {c : SheafScalars S.X₃}
  (h : S.ShortExact) (hf : Compatible a b S.f) (hg : Compatible b c S.g)

include h hf hg

theorem finiteCohomology_extension (ha : a.FiniteCohomology) (hc : c.FiniteCohomology) :
    b.FiniteCohomology where
  finite q := by
    have := ha.finite q
    have := hc.finite q
    exact finite_exact (exact_maps h hf hg q)
  bounded := by
    filter_upwards [ha.bounded, hc.bounded] with q hq hq'
    exact subsingleton_exact (exact_maps h hf hg q)

theorem finiteCohomology_quotient (ha : a.FiniteCohomology) (hb : b.FiniteCohomology) :
    c.FiniteCohomology where
  finite q := by
    have := hb.finite q
    have := ha.finite (q+1)
    exact finite_exact (exact_connecting h hf hg q)
  bounded := by
    obtain ⟨n, hn⟩ := eventually_atTop.1 ha.bounded
    filter_upwards [eventually_ge_atTop n, hb.bounded] with q hq hq'
    have := hn (q+1) (by omega)
    exact subsingleton_exact (exact_connecting h hf hg q)

end ComplexGeometry.SheafScalars
