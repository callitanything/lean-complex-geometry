module

public import Mathlib.CategoryTheory.Abelian.Basic
public import ComplexGeometry.Sheaf.Cohomology.Scalar.Kernel
public import ComplexGeometry.Sheaf.Cohomology.Scalar.Euler
public import ComplexGeometry.Sheaf.Cohomology.Scalar.Finiteness
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Geometry.Manifold.StructureGroupoid
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset

/-!
# Finiteness and Euler additivity in a four-term exact sequence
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
  {A B C D : Sheaf J AddCommGrpCat.{0}}
  {a : SheafScalars A} {b : SheafScalars B} {c : SheafScalars C} {d : SheafScalars D}
  {f : A ⟶ B} {g : B ⟶ C} {k : C ⟶ D}

variable (hf : Compatible a b f) (hg : Compatible b c g) (hk : Compatible c d k)
  (w : f ≫ g = 0) (w' : g ≫ k = 0)
  (he : (ShortComplex.mk f g w).Exact)
  (he' : (ShortComplex.mk g k w').Exact)
  (hm : Mono f) (hp : Epi k)

include hf hg hk he he' hm hp

/-- From an exact sequence with four terms, deduce finiteness for
the third term and compute its Euler characteristic. -/
theorem four_terms (ha : FiniteCohomology a) (hb : FiniteCohomology b)
    (hd : FiniteCohomology d) :
    FiniteCohomology c ∧ c.eulerChar = b.eulerChar + d.eulerChar - a.eulerChar := by
  let u := kernel.lift k g w'
  have hu : u ≫ kernel.ι k = g := kernel.lift_ι k g w'
  have hfu : f ≫ u = 0 := by
    apply (cancel_mono (kernel.ι k)).mp
    rw [Category.assoc, hu, w, zero_comp]
  let S := ShortComplex.mk f u hfu
  let φ : S ⟶ ShortComplex.mk f g w :=
    ShortComplex.homMk (𝟙 _) (𝟙 _) (kernel.ι k)
      (by simp [S]) (by simpa [S] using hu.symm)
  have hs : S.ShortExact := by
    have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 A))
    have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 B))
    have : Mono φ.τ₃ := inferInstanceAs (Mono (kernel.ι k))
    exact ShortComplex.ShortExact.mk'
      ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr he) hm he'.epi_kernelLift
  have ht : (ShortComplex.kernelSequence k).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact k)
      (inferInstanceAs (Mono (kernel.ι k))) hp
  have h₁ := finiteCohomology_quotient hs hf (hk.kernel_lift hg w') ha hb
  have h₂ := finiteCohomology_extension ht hk.kernel_ι hk h₁ hd
  have H := eulerChar_add hs hf (hk.kernel_lift hg w') ha hb h₁
  have K := eulerChar_add ht hk.kernel_ι hk h₁ h₂ hd
  exact ⟨h₂,by omega⟩

end ComplexGeometry.SheafScalars
