/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Cohomology/DegreeZero.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Singular.Reduced
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity

/-!
# Degree-zero singular cohomology as functions on path components

Let `k` be a commutative ring and `X` a space. A class `u ∈ H⁰(X; k)` has a value
`u(x) ∈ k` at every point `x : X` (`TauCeti.singularCohomologyZeroEval`): the Kronecker pairing of
`u` with the class `[x] ∈ H₀(X; k)` of the point, equivalently the value at the unique point of the
pullback of `u` along `x : pt ⟶ X` (`TauCeti.singularCohomologyZeroEval_naturality`). On the class
of a `0`-cocycle it is the value of the cocycle on the point
(`TauCeti.singularCohomologyZeroEval_homologyπ`). These values identify `H⁰(X; k)` with the
functions `X → k` that are constant on path components:

* a class is determined by its values (`TauCeti.singularCohomologyZero_ext`), since the Kronecker
  map `H⁰(X; k) ⟶ Hom(H₀(X; k), k)` is bijective and the point classes generate `H₀(X; k)`;
* its values agree at points joined by a path (`TauCeti.singularCohomologyZeroEval_eq_of_joined`);
* conversely every function constant on path components is the function of values of a class
  (`TauCeti.exists_singularCohomologyZeroEval_eq`), through Mathlib's identification of `H₀(X; k)`
  with the coproduct of copies of `k` over the path components.

The unit of the cup product, the class `TopCat.singularCohomologyZeroOne` of the constant
cocycle `1`, has the value `1` everywhere, and on a path-connected space every degree-zero class
is its value at any point times the unit
(`TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne`), so evaluation at a point
gives a `k`-linear equivalence `H⁰(X; k) ≃ₗ[k] k` (`TauCeti.singularCohomologyZeroEvalEquiv`);
in particular the unit spans `H⁰(X; k)` (`TauCeti.span_singularCohomologyZeroOne_eq_top`).
Pulling back along the constant map at `x` gives the value at `x` times the unit
(`TauCeti.singularCohomologyMap_const_eq_singularCohomologyZeroEval_smul`), which reduces
multiplicativity of the values for the cup product
(`TauCeti.singularCohomologyZeroEval_singularCup`) to the unit law on a point, and implies that
restricting `pr₂^* b + pr₁^* θ ⌣ pr₂^* c` along `TopCat.prodFiberInclusion X Y p` yields
`b + θ(p) • c` (`TopCat.singularCohomologyMap_prodFiberInclusion_add_singularCup`).

Consequently invertibility in `H⁰(X; k)` can be tested pointwise, one path component at a time: a
square matrix of degree-zero classes whose matrices of values are invertible at every point is
invertible for the cup product (`TauCeti.exists_singularCup_matrix_eq_one`), and in particular a
class whose values are units is a unit (`TauCeti.exists_singularCup_eq_one`). The inverse has, at
every point, the inverse matrix of values; it is a class because the matrix of values, and so its
inverse, is constant on path components. The cup product with a unit is a bijection of the
cohomology with any coefficients (`TauCeti.bijective_singularCup_left_of_singularCup_eq_one`), so
the cup product with a class whose values are units is bijective in every degree
(`TauCeti.bijective_singularCup_left_of_forall_isUnit`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1 (`H⁰(X; G)` is the group of functions `X → G` constant on path components) and
  Section 3.2.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology

universe w v u

namespace TauCeti

section Kronecker

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] {R M : C}

end Kronecker

variable {k : Type w} [CommRing k]

section Eval

variable {X Y : TopCat.{w}}

/-- **The value of a degree-zero class at a point**: the value `u(x) ∈ k` of
`u ∈ H⁰(X; k)` at `x : X` is the Kronecker pairing of `u` with the class `[x] ∈ H₀(X; k)` of the
point. -/
def singularCohomologyZeroEval (x : X) :
    X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0 →ₗ[k] k where
  toFun u := (singularHomology₀Section (𝟙_ (ModuleCat.{w} k)) x ≫
    X.singularKronecker k 0 u).hom (1 : k)
  map_add' u v := by simp
  map_smul' a u := by simp

lemma singularCohomologyZeroEval_apply (x : X)
    (u : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0) :
    singularCohomologyZeroEval x u =
      (singularHomology₀Section (𝟙_ (ModuleCat.{w} k)) x ≫
        X.singularKronecker k 0 u).hom (1 : k) :=
  (rfl)

/-- **A degree-zero class is determined by its values at the points.** -/
theorem singularCohomologyZero_ext
    {u v : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0}
    (h : ∀ x : X, singularCohomologyZeroEval x u = singularCohomologyZeroEval x v) : u = v := by
  refine (X.singularKronecker_bijective_zero k).1
    (singularHomology₀_hom_ext _ fun x ↦ ?_)
  ext
  exact h x

/-- **The values of a degree-zero class are constant on path components.** -/
theorem singularCohomologyZeroEval_eq_of_joined {x y : X} (h : Joined x y)
    (u : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0) :
    singularCohomologyZeroEval x u = singularCohomologyZeroEval y u := by
  rw [singularCohomologyZeroEval_apply, singularCohomologyZeroEval_apply,
    singularHomology₀Section_eq_of_joined _ h]

end Eval

end TauCeti

namespace TopCat

variable {k : Type w} [CommRing k] (X : TopCat.{w})

end TopCat

namespace TauCeti

variable {k : Type w} [CommRing k]

section Unit

variable {X : TopCat.{w}}

end Unit

section Invertibility

variable {X : TopCat.{w}} {ι : Type*} [Fintype ι] [DecidableEq ι]

end Invertibility

end TauCeti

namespace TopCat

open CartesianMonoidalCategory

variable {k : Type w} [CommRing k] (M : ModuleCat.{w} k)

end TopCat
