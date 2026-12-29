/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Cohomology/UniversalCoefficient.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.Algebra.Homology.UniversalCoefficient.Basic

/-!
# The universal coefficient theorem for singular cohomology

Let `k` be a hereditary commutative ring, expressed by requiring every `k`-module to have
projective dimension at most one. This holds for principal ideal domains, for instance `ℤ`
(`ModuleCat.hasProjectiveDimensionLE_one_of_isPrincipalIdealRing`). Let `R` be a projective
`k`-module, for instance `k` itself, and let `M` be any `k`-module. For a topological space `X`,
the singular chain modules `Cₙ(X; R) = ⨁ R` are projective (`SSet.projective_chainComplex_X`).
Their cycles are then projective and split off the terms
(`TauCeti.Algebra.Homology.HomologicalComplex.Projective.Dimension`). These are the hypotheses
of the algebraic universal coefficient sequence
(`TauCeti.Algebra.Homology.UniversalCoefficient.Basic`), so

`0 ⟶ Ext¹(Hₙ(X; R), M) ⟶ Hⁿ⁺¹(X; R, M) ⟶ Hom(Hₙ₊₁(X; R), M) ⟶ 0`

is exact, where the second map is the Kronecker map `TopCat.singularKronecker` evaluating
cohomology classes on homology classes.  The sequence splits, and the Kronecker map is surjective
in every degree; in degree `0` it is bijective (`TopCat.singularKronecker_bijective_zero`).  Both
maps are natural in `X`.  The splitting `TopCat.singularKroneckerSection`, and the resulting
decomposition `TopCat.singularUniversalCoefficientEquiv`, depend on a chosen retraction of the
cycles in each degree and need not be natural in `X`.

With `k = R = ℤ` this is the classical sequence
`0 ⟶ Ext(Hₙ(X; ℤ), M) ⟶ Hⁿ⁺¹(X; M) ⟶ Hom(Hₙ₊₁(X; ℤ), M) ⟶ 0` for an abelian group `M`.  For an
injective coefficient module the `Ext¹` term vanishes and the Kronecker map is an isomorphism over
any ring (`TopCat.singularKroneckerEquiv`).

Over an arbitrary commutative ring `k` the cycles of the singular chain complex need not split off,
and there is no such short exact sequence in general.  It survives, with vanishing `Ext¹` term,
when the homology is projective: if `R` and every `Hₙ(X; R)` are projective, the singular chain
complex is a complex of projective modules with projective homology, so its cycles are projective
and split off (`ChainComplex.isSplitMono_iCycles_of_projective_homology`), and the Kronecker map
is an isomorphism `Hⁿ(X; R, M) ≃ₗ[k] Hom(Hₙ(X; R), M)` in every degree
(`TopCat.singularKroneckerEquivOfProjectiveHomology`).

Over a hereditary ring (in any universe, including `ℤ`), a single projective homology module
already kills the `Ext¹` term next to it: if `Hₙ(X; R)` is projective, the Kronecker map is an
isomorphism in degree `n + 1` (`TopCat.singularKronecker_bijective_succ_of_projective_homology`,
`TopCat.singularKroneckerEquivSuccOfProjectiveHomology`). So if `Hₙ(X; R)` is projective and
`Hₙ₊₁(X; R) = 0`, then `Hⁿ⁺¹(X; R, M) = 0`
(`TopCat.isZero_singularCohomology_succ_of_projective_homology`), and likewise for pairs. For
instance, integral cohomology vanishes above the top degree of a space whose integral homology is
free in that degree and zero above it, while in the top degree it need not be torsion-free.

## Main declarations

* `TopCat.singularKronecker_bijective_of_projective_homology` and
  `TopCat.singularKroneckerEquivOfProjectiveHomology`: over any commutative ring, the Kronecker
  map is an isomorphism when the coefficients and the homology are projective.
* `TopPair.singularKronecker_bijective_of_projective_homology` and
  `TopPair.singularKroneckerEquivOfProjectiveHomology`: the same for relative cohomology of a
  pair whose relative homology is projective.
* `TopCat.singularKroneckerLinearEquivOfProjectiveHomology` and
  `TopPair.singularKroneckerLinearEquivOfProjectiveHomology`: the same isomorphisms into the
  modules of `k`-linear maps `Hₙ(X; R) →ₗ[k] M` and `Hₙ(X, A; R) →ₗ[k] M`.
* `TopCat.singularCohomologyLinearEquivOfHomologyLinearEquiv`: with homology projective below `n`
  and `Hₙ(X; k) ≃ₗ[k] k`, evaluation on the homology class corresponding to `1` is an isomorphism
  `Hⁿ(X; k, M) ≃ₗ[k] M`.
* `TopCat.isZero_singularCohomology_of_projective_homology_lt`,
  `TopCat.finite_singularCohomology_of_projective_homology_lt` and
  `TopCat.free_singularCohomology_of_projective_homology_lt`: with projective homology below
  degree `n`, `Hⁿ(X; R, M)` vanishes when `Hₙ(X; R)` does, is finitely generated when `Hₙ(X; R)`
  is projective and finitely generated and `M` is finitely generated, and is free when `Hₙ(X; R)`
  is free of finite rank and `M` is free.
* `TopCat.singularKronecker_bijective_of_projective_homology_lt` and
  `TopCat.injective_homologyMap_linearYonedaObjMap_of_projective_homology_lt`: the Kronecker map
  is bijective in degree `n` when the homology is projective below `n`, so that an injective map
  of coefficient modules is injective on cohomology in degree `n`.
* `TopCat.injective_homologyMap_linearYonedaObjMap_one`: an injective map of coefficient modules
  is injective on `H¹` of every space.
* `TopCat.singularKroneckerEquivOne`: for free coefficients the Kronecker map is an isomorphism
  `H¹(X; R, M) ≃ₗ[k] Hom(H₁(X; R), M)` for every space `X`.
* `TopCat.singularCohomology_one_ext`: for free coefficients a class of `H¹(X; R, M)` is
  determined by its Kronecker pairings.
* `TopCat.isAddTorsionFree_singularCohomology_one`: for free `R` and torsion-free `M`,
  `H¹(X; R, M)` is torsion-free.
* `TopPair.singularKronecker_bijective_of_projective_homology_lt`: the relative Kronecker map is
  bijective in degree `n` when the relative homology is projective below `n`, for instance when it
  vanishes there.
* `TopCat.singularKronecker_bijective_succ_of_projective_homology`,
  `TopCat.singularKroneckerEquivSuccOfProjectiveHomology`,
  `TopCat.isZero_singularCohomology_succ_of_projective_homology` and their `TopPair` versions: over
  a hereditary ring (in any universe), the Kronecker map is an isomorphism in degree `n + 1` when
  `Hₙ(X; R)` is projective, and cohomology vanishes in degree `n + 1` when moreover
  `Hₙ₊₁(X; R) = 0`.
* `TopCat.singularExtToCohomology`: the map `Ext¹(Hₙ(X; R), M) →ₗ[k] Hⁿ⁺¹(X; R, M)`, computed on
  extension classes by `TopCat.singularExtToCohomology_extClass_comp_mk₀`.
* `TopCat.singularExtToCohomology_injective` and
  `TopCat.exact_singularExtToCohomology_singularKronecker`: exactness at the first two places.
* `TopCat.singularKroneckerSection` and `TopCat.singularKronecker_singularKroneckerSection`: a
  `k`-linear right inverse of the Kronecker map, so that `TopCat.singularKronecker_surjective`
  gives exactness at the last place and the sequence splits.
* `TopCat.singularUniversalCoefficientEquiv`: the resulting decomposition
  `Hⁿ⁺¹(X; R, M) ≃ₗ[k] Ext¹(Hₙ(X; R), M) × Hom(Hₙ₊₁(X; R), M)`.
* `TopCat.singularExtToCohomology_naturality`: naturality of the first map in `X`; the naturality
  of the Kronecker map is `TopCat.singularKronecker_naturality`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1, Theorem 3.2.
* C. Weibel, *An Introduction to Homological Algebra*, Section 3.6.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Abelian

universe w

namespace TopCat

section ProjectiveHomologyBelow

variable {k : Type*} [CommRing k] (X : TopCat.{w}) {R : ModuleCat.{w} k} [Module.Projective k R]

/-- **The universal coefficient theorem below the first non-projective homology**, over any
commutative ring `k`: for a projective coefficient module `R`, if the singular homology modules
`Hⱼ(X; R)` are projective for `j < n`, the Kronecker map `Hⁿ(X; R, M) →ₗ[k] (Hₙ(X; R) ⟶ M)` is
bijective, for every module `M`. For `n = 1` the hypothesis is that `H₀(X; R)` is projective, which
holds for free `R` (`ModuleCat.free_singularHomology_zero`). -/
theorem singularKronecker_bijective_of_projective_homology_lt (M : ModuleCat.{w} k) (n : ℕ)
    (h : ∀ j < n, Projective (((singularHomologyFunctor (ModuleCat.{w} k) j).obj R).obj X)) :
    Function.Bijective (X.singularKronecker (R := R) (M := M) k n) := by
  rw [singularKronecker_def]
  -- `Hⱼ(X; R)` is by definition the homology of the singular chain complex `C(X; R)`.
  exact TauCeti.ChainComplex.kronecker_bijective_of_projective_homology_lt n h

/-- **The universal coefficient isomorphism in degree one**: for a free coefficient module `R`,
the Kronecker map is a `k`-linear equivalence `H¹(X; R, M) ≃ₗ[k] (H₁(X; R) ⟶ M)` for every space
`X` and every module `M`, because `H₀(X; R)` is free (`ModuleCat.free_singularHomology_zero`). -/
def singularKroneckerEquivOne [Module.Free k R] (M : ModuleCat.{w} k) :
    X.singularCohomology R k M 1 ≃ₗ[k]
      (((singularHomologyFunctor (ModuleCat.{w} k) 1).obj R).obj X ⟶ M) :=
  LinearEquiv.ofBijective _ <| X.singularKronecker_bijective_of_projective_homology_lt M 1
    fun j hj ↦ by
      obtain rfl : j = 0 := by omega
      exact ModuleCat.projective_of_free (Module.Free.chooseBasis k _)

/-- The equivalence `TopCat.singularKroneckerEquivOne` is the Kronecker map. -/
@[simp]
lemma singularKroneckerEquivOne_apply [Module.Free k R] (M : ModuleCat.{w} k)
    (α : X.singularCohomology R k M 1) :
    X.singularKroneckerEquivOne M α = X.singularKronecker k 1 α :=
  (rfl)

end ProjectiveHomologyBelow

section ProjectiveHomology

variable {k : Type*} [CommRing k] (X : TopCat.{w}) (R M : ModuleCat.{w} k) [Module.Projective k R]
  [hX : ∀ n, Projective (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X)]

/-- **The universal coefficient theorem with projective homology**, over any commutative ring `k`:
for a projective coefficient module `R`, if the singular homology modules `Hₙ(X; R)` are all
projective, the Kronecker map `Hⁿ(X; R, M) →ₗ[k] (Hₙ(X; R) ⟶ M)` is bijective in every degree,
for every module `M`.  The singular chain modules are projective, so the cycles split off and the
`Ext¹` term of the universal coefficient sequence vanishes. -/
theorem singularKronecker_bijective_of_projective_homology (n : ℕ) :
    Function.Bijective (X.singularKronecker (R := R) (M := M) k n) :=
  X.singularKronecker_bijective_of_projective_homology_lt M n fun j _ ↦ hX j

/-- **The universal coefficient isomorphism with projective homology**: over any commutative ring,
for a projective coefficient module `R` such that every `Hₙ(X; R)` is projective, the Kronecker
map is a `k`-linear equivalence `Hⁿ(X; R, M) ≃ₗ[k] (Hₙ(X; R) ⟶ M)`.  This applies to `R = k`
whenever every `Hₙ(X; k)` is a free `k`-module, as for spheres. -/
def singularKroneckerEquivOfProjectiveHomology (n : ℕ) :
    X.singularCohomology R k M n ≃ₗ[k]
      (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X ⟶ M) :=
  LinearEquiv.ofBijective _ (X.singularKronecker_bijective_of_projective_homology R M n)

/-- **The universal coefficient isomorphism with projective homology, into linear maps**: the
equivalence `TopCat.singularKroneckerEquivOfProjectiveHomology`, with the morphisms
`Hₙ(X; R) ⟶ M` read as `k`-linear maps, `Hⁿ(X; R, M) ≃ₗ[k] (Hₙ(X; R) →ₗ[k] M)`. -/
def singularKroneckerLinearEquivOfProjectiveHomology (n : ℕ) :
    X.singularCohomology R k M n ≃ₗ[k]
      (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X →ₗ[k] M) :=
  X.singularKroneckerEquivOfProjectiveHomology R M n ≪≫ₗ ModuleCat.homLinearEquiv

/-- The equivalence `TopCat.singularKroneckerLinearEquivOfProjectiveHomology` is the linear map
underlying the Kronecker map. -/
@[simp]
lemma singularKroneckerLinearEquivOfProjectiveHomology_apply (n : ℕ)
    (α : X.singularCohomology R k M n) :
    X.singularKroneckerLinearEquivOfProjectiveHomology R M n α =
      (X.singularKronecker k n α).hom :=
  (rfl)

/-- The inverse of `TopCat.singularKroneckerLinearEquivOfProjectiveHomology` sends a linear map
`φ : Hₙ(X; R) →ₗ[k] M` to the class whose Kronecker pairing is `φ`. -/
@[simp]
lemma singularKronecker_singularKroneckerLinearEquivOfProjectiveHomology_symm (n : ℕ)
    (φ : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X →ₗ[k] M) :
    X.singularKronecker k n ((X.singularKroneckerLinearEquivOfProjectiveHomology R M n).symm φ) =
      ModuleCat.ofHom φ := by
  ext x
  rw [← singularKroneckerLinearEquivOfProjectiveHomology_apply, LinearEquiv.apply_symm_apply,
    ModuleCat.hom_ofHom]

end ProjectiveHomology

section HomologyLinearEquiv

variable {k : Type w} [CommRing k] (X : TopCat.{w}) (M : ModuleCat.{w} k) {n : ℕ}
  (hP : ∀ j < n,
    Projective (((singularHomologyFunctor (ModuleCat.{w} k) j).obj (ModuleCat.of k k)).obj X))
  (e : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj X ≃ₗ[k] k)

end HomologyLinearEquiv

section Hereditary

variable {k : Type w} [CommRing k] [∀ V : ModuleCat.{w} k, HasProjectiveDimensionLE V 1]
  (X : TopCat.{w}) (R M : ModuleCat.{w} k) [Module.Projective k R]

/-- **The splitting of the universal coefficient sequence** of singular cohomology over a
hereditary commutative ring: a `k`-linear right inverse `Hom(Hₙ(X; R), M) →ₗ[k] Hⁿ(X; R, M)` of the
Kronecker map.  It sends `g` to the class of the cocycle `Cₙ(X; R) ⟶ Zₙ ⟶ Hₙ(X; R) ⟶ M`, through
a chosen retraction of the inclusion of the singular cycles, and need not be natural in `X`. -/
def singularKroneckerSection (n : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X ⟶ M) →ₗ[k]
      X.singularCohomology R k M n :=
  TauCeti.ChainComplex.kroneckerSection k ((toSSet.obj X).chainComplex R) M n

/-- `TopCat.singularKroneckerSection` is a right inverse of the Kronecker map. -/
@[simp]
lemma singularKronecker_singularKroneckerSection (n : ℕ)
    (g : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X ⟶ M) :
    X.singularKronecker k n (X.singularKroneckerSection R M n g) = g := by
  rw [singularKronecker_def]
  exact TauCeti.ChainComplex.kronecker_kroneckerSection (X := (toSSet.obj X).chainComplex R) n g

/-- **Surjectivity in the universal coefficient sequence**: over a hereditary commutative ring,
every
morphism `Hₙ(X; R) ⟶ M` is the evaluation of a class in `Hⁿ(X; R, M)`. -/
theorem singularKronecker_surjective (n : ℕ) :
    Function.Surjective (X.singularKronecker (R := R) (M := M) k n) :=
  fun g ↦ ⟨X.singularKroneckerSection R M n g, X.singularKronecker_singularKroneckerSection R M n g⟩

end Hereditary

section HereditarySingleDegree

variable {k : Type*} [CommRing k] [∀ V : ModuleCat.{w} k, HasProjectiveDimensionLE V 1]
  (X : TopCat.{w}) (R M : ModuleCat.{w} k) [Module.Projective k R]

end HereditarySingleDegree

end TopCat

namespace TopPair

section ArbitraryCommRing

variable {k : Type*} [CommRing k] (P : TopPair.{w}) (R M : ModuleCat.{w} k)
  [Module.Projective k R]

/-- **The relative universal coefficient theorem below the first non-projective homology**, over
any commutative ring `k`: for a projective coefficient module `R`, if the relative singular
homology modules `Hⱼ(X, A; R)` of a pair are projective for `j < n`, for instance zero, the
relative Kronecker map `Hⁿ(X, A; R, M) →ₗ[k] (Hₙ(X, A; R) ⟶ M)` is bijective, for every module
`M`. -/
theorem singularKronecker_bijective_of_projective_homology_lt
    [Linear k (ModuleCat.{w} k)] (n : ℕ) (h : ∀ j < n, Projective (P.singularHomology R j)) :
    Function.Bijective (P.singularKronecker (R := R) (M := M) k n) := by
  rw [singularKronecker_def]
  -- `Hⱼ(X, A; R)` is by definition the homology of the relative singular chain complex, whose
  -- terms are retracts of the absolute singular chain modules, hence projective.
  exact TauCeti.ChainComplex.kronecker_bijective_of_projective_homology_lt n h

variable [hP : ∀ n, Projective (P.singularHomology R n)]

/-- **The relative universal coefficient theorem with projective homology**, over any commutative
ring `k`: for a projective coefficient module `R`, if the relative singular homology modules
`Hₙ(X, A; R)` of a pair are all projective, the relative Kronecker map
`Hⁿ(X, A; R, M) →ₗ[k] (Hₙ(X, A; R) ⟶ M)` is bijective in every degree, for every module `M`. -/
theorem singularKronecker_bijective_of_projective_homology
    [Linear k (ModuleCat.{w} k)] (n : ℕ) :
    Function.Bijective (P.singularKronecker (R := R) (M := M) k n) :=
  P.singularKronecker_bijective_of_projective_homology_lt R M n fun j _ ↦ hP j

/-- **The relative universal coefficient isomorphism with projective homology**: over any
commutative ring, for a projective coefficient module `R` such that every relative homology module
`Hₙ(X, A; R)` is projective, the relative Kronecker map is a `k`-linear equivalence
`Hⁿ(X, A; R, M) ≃ₗ[k] (Hₙ(X, A; R) ⟶ M)`. -/
def singularKroneckerEquivOfProjectiveHomology (n : ℕ) :
    P.singularCohomology R k M n ≃ₗ[k] (P.singularHomology R n ⟶ M) :=
  LinearEquiv.ofBijective _ (P.singularKronecker_bijective_of_projective_homology R M n)

/-- The equivalence `TopPair.singularKroneckerEquivOfProjectiveHomology` is the relative Kronecker
map. -/
@[simp]
lemma singularKroneckerEquivOfProjectiveHomology_apply (n : ℕ)
    (α : P.singularCohomology R k M n) :
    P.singularKroneckerEquivOfProjectiveHomology R M n α = P.singularKronecker k n α :=
  (rfl)

end ArbitraryCommRing

section HereditarySingleDegree

variable {k : Type*} [CommRing k] [∀ V : ModuleCat.{w} k, HasProjectiveDimensionLE V 1]
  (P : TopPair.{w}) (R M : ModuleCat.{w} k) [Module.Projective k R]

end HereditarySingleDegree

end TopPair
