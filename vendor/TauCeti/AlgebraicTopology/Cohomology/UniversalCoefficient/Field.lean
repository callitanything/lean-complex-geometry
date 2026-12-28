/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Cohomology/UniversalCoefficient/Field.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.LinearAlgebra.Determinant.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Universal coefficients over a field

Over a field `k` every module is free, so the singular homology `Hₙ(X; k)` of a space `X` is
projective in every degree and the universal coefficient theorem with projective homology
(`TopCat.singularKroneckerEquivOfProjectiveHomology`) applies with no hypothesis on `X`: the
`Ext¹` term vanishes and the Kronecker map identifies singular cohomology with the dual of singular
homology,

`Hⁿ(X; k) ≃ₗ[k] Module.Dual k (Hₙ(X; k))`.

The identification is the Kronecker pairing, so it is natural in `X`: the pull-back along a
continuous map corresponds to the transpose of the push-forward on homology.  Consequently
`Hⁿ(X; k)` is finite-dimensional exactly when `Hₙ(X; k)` is, and the two have the same `finrank`
(both are zero in the infinite-dimensional case).  The same holds for the relative cohomology and
homology of a topological pair.  For a continuous self-map `g` of `X`, the endomorphisms
`𝟙 - g^*` of `Hⁿ(X; k)` and `𝟙 - g_*` of `Hₙ(X; k)` have the same determinant, and `g^*` and
`g_*` have the same characteristic polynomial when `Hₙ(X; k)` is finite-dimensional.  For an
arbitrary coefficient module `M` the isomorphism `Hⁿ(X; k, M) ≃ₗ[k] (Hₙ(X; k) ⟶ M)` is
`TopCat.singularKroneckerEquivOfProjectiveHomology` itself, whose projectivity hypotheses are found
by instance search over a field.

## Main declarations

* `TopCat.singularCohomologyDualEquiv`: the natural isomorphism
  `Hⁿ(X; k) ≃ₗ[k] Module.Dual k (Hₙ(X; k))`, characterized by
  `TopCat.singularCohomologyDualEquiv_apply` and
  `TopCat.singularKronecker_singularCohomologyDualEquiv_symm`, with naturality
  `TopCat.singularCohomologyDualEquiv_singularCohomologyMap`.
* `TopCat.finrank_singularCohomology` and `TopCat.finite_singularCohomology_iff`: cohomology and
  homology over a field have the same `finrank` (zero when infinite-dimensional) and are
  finite-dimensional together.
* `TopPair.singularCohomologyDualEquiv`, its naturality
  `TopPair.singularCohomologyDualEquiv_singularCohomologyMap`, `TopPair.finrank_singularCohomology`
  and `TopPair.finite_singularCohomology_iff`: the same for relative cohomology of a pair.
* `TopCat.det_id_sub_singularCohomologyMap`: for a continuous self-map `g`, the endomorphisms
  `𝟙 - g^*` of `Hⁿ(X; k)` and `𝟙 - g_*` of `Hₙ(X; k)` have the same determinant.
* `TopCat.charpoly_singularCohomologyMap`: for a continuous self-map `g`, `g^*` on `Hⁿ(X; k)` and
  `g_*` on `Hₙ(X; k)` have the same characteristic polynomial.
* `TopCat.singularCohomologyMap_eq_singularCohomologyMap_iff`: two continuous maps induce the same
  map on `Hⁿ(·; k)` exactly when they induce the same map on `Hₙ(·; k)`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1, Theorem 3.2 and the discussion of field coefficients following it.
-/

public section

noncomputable section

open CategoryTheory Module AlgebraicTopology

universe w

variable {k : Type w} [Field k]

namespace TopCat

variable (X : TopCat.{w})

/-- **The universal coefficient theorem over a field**: singular cohomology with coefficients in
a field `k` is the dual of singular homology, `Hⁿ(X; k) ≃ₗ[k] Module.Dual k (Hₙ(X; k))`.  It sends
a class to the linear form underlying its Kronecker pairing
(`TopCat.singularCohomologyDualEquiv_apply`). -/
def singularCohomologyDualEquiv (n : ℕ) :
    X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n ≃ₗ[k]
      Dual k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj X) :=
  X.singularKroneckerLinearEquivOfProjectiveHomology _ _ n

/-- The equivalence `TopCat.singularCohomologyDualEquiv` is the Kronecker map. -/
@[simp]
lemma singularCohomologyDualEquiv_apply (n : ℕ)
    (α : X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    X.singularCohomologyDualEquiv n α = (X.singularKronecker k n α).hom :=
  X.singularKroneckerLinearEquivOfProjectiveHomology_apply _ _ n α

/-- The inverse of `TopCat.singularCohomologyDualEquiv` sends a linear form `φ` to the class whose
Kronecker pairing is `φ`. -/
@[simp]
lemma singularKronecker_singularCohomologyDualEquiv_symm (n : ℕ)
    (φ : Dual k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj X)) :
    X.singularKronecker k n ((X.singularCohomologyDualEquiv n).symm φ) = ModuleCat.ofHom φ := by
  rw [singularCohomologyDualEquiv]
  exact X.singularKronecker_singularKroneckerLinearEquivOfProjectiveHomology_symm
    (ModuleCat.of k k) (ModuleCat.of k k) n φ

/-- Over a field, singular cohomology and singular homology have the same `finrank` in every
degree.  When `Hₙ(X; k)` is infinite-dimensional both sides have `finrank` zero; their cardinal
dimensions then need not agree. -/
@[simp]
theorem finrank_singularCohomology (n : ℕ) :
    finrank k (X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) =
      finrank k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj X) :=
  (X.singularCohomologyDualEquiv n).finrank_eq.trans Subspace.dual_finrank_eq

/-- Over a field, singular cohomology is finite-dimensional in a given degree exactly when singular
homology is. -/
theorem finite_singularCohomology_iff (n : ℕ) :
    Module.Finite k (X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) ↔
      Module.Finite k
        (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj X) :=
  (Module.Finite.equiv_iff (X.singularCohomologyDualEquiv n)).trans (finite_dual_iff k)

end TopCat

namespace TopPair

variable (P : TopPair.{w})

end TopPair
