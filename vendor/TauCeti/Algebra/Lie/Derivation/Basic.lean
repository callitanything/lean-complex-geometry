/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Lie/Derivation/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.NonUnitalNonAssocAlgebra
public import Mathlib.Algebra.Lie.Submodule
public import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.AdjointAction.Basic

/-!
# Derivations of a non-associative algebra

A **derivation** of an algebra `A` is a linear map `D` obeying the Leibniz rule
`D (x * y) = D x * y + x * D y`.  Nothing in that rule asks the multiplication to be associative,
commutative or unital, and the derivations of any algebra are closed under the commutator
`⁅D, E⁆ = D ∘ E - E ∘ D`, so they always form a Lie algebra `Der A`.  Mathlib has this construction
twice over, but only in special cases: `Derivation R A M` needs `A` commutative and associative, and
`LieDerivation R L M` needs the multiplication to be a Lie bracket.  Two of the exceptional Lie
algebras are derivation algebras of algebras of neither kind -- `G₂ = Der 𝕆` for the octonions
(`TauCeti.Octonion`) and `F₄ = Der H₃(𝕆)` for the Albert algebra -- so this file builds `Der A` for
an arbitrary non-unital non-associative algebra, and records that both Mathlib constructions are
instances of it.

## Main definitions

* `TauCeti.derivationLieAlgebra R A`: the derivations of `A`, as a Lie subalgebra of
  `Module.End R A`.
* `TauCeti.innerDerivation`: for an associative algebra, the inner derivations `z ↦ ⁅z, -⁆`, as a
  homomorphism of Lie algebras `A →ₗ⁅R⁆ Der A`.
* `TauCeti.stableDerivations`: the Lie subalgebra of derivations preserving a fixed submodule.
* `TauCeti.stableDerivations.lieSubmodule`: that submodule, as a Lie module over the derivations
  preserving it.
* `TauCeti.derivationLieAlgebraCongr`: an isomorphism of algebras induces an isomorphism of their
  derivation Lie algebras, by conjugation.

## Main results

* `TauCeti.derivationLieAlgebra.leibniz`: the Leibniz rule, and its operator form
  `TauCeti.derivationLieAlgebra.lie_mulLeft`: `⁅D, L_a⁆ = L_{D a}`;
  `TauCeti.derivationLieAlgebra.apply_one_eq_zero`: a derivation of a unital algebra kills the
  unit; and `TauCeti.derivationLieAlgebra.apply_mul_eq_zero`: its constants are closed under
  multiplication.
* `TauCeti.ad_mem_derivationLieAlgebra_commutatorRing`: the adjoint action of a Lie algebra is by
  derivations -- the Jacobi identity in Leibniz form; and
  `TauCeti.ad_mem_derivationLieAlgebra`: the same for the commutator of an associative algebra.
* `TauCeti.lie_innerDerivation`: the bracket `⁅D, ad z⁆` of a derivation with an inner derivation
  is the inner derivation `ad (D z)`.
* `TauCeti.derivationEquivDerivationLieAlgebra`: for a commutative associative algebra, `Der A` is
  Mathlib's `Derivation R A A` with its Lie structure.
* `TauCeti.derivationLieAlgebraCommutatorRingEquivLieDerivation`: for a Lie algebra `L`, the
  derivations of the underlying non-associative algebra `CommutatorRing L` are Mathlib's
  `LieDerivation R L L`.

## Implementation notes

`Der A` is a *bundled Lie subalgebra* of `Module.End R A` rather than a fresh carrier type with
hand-built instances: the `LieRing` and `LieAlgebra R` structures, the `Module R`-structure, the
action of `Der A` on `A` as a Lie module, and the lattice API then all come from Mathlib's
`LieSubalgebra`, and the only thing left to prove is that the commutator of two derivations is a
derivation.  This is also why the base is a `CommRing` and `A` a `NonUnitalNonAssocRing`: a Lie ring
is an additive *group*, so the semiring-level hypotheses under which the Leibniz rule still makes
sense do not suffice to make `Der A` one.

The Leibniz rule is preserved by sums and by scalar multiples because the multiplication of `A` is
`R`-bilinear, and by the commutator because the mixed terms `D x * E y` and `E x * D y` occur
in the expansions of both `D (E (x * y))` and `E (D (x * y))` and cancel on subtraction. The
remaining terms give the Leibniz rule for `⁅D, E⁆`.

The Lie bracket of `Module.End R A` is the ring commutator, which Mathlib deliberately keeps out of
the global instance set (`LieRing.ofAssociativeRing`) because it clashes with the module action; it
is a local instance here, exactly as in `Mathlib/Algebra/Lie/OfAssociative.lean`.  A file consuming
`derivationLieAlgebra` needs the same `attribute [local instance 100] LieRing.ofAssociativeRing`
line in order to *state* facts about `Module.End R A` as a Lie algebra, but not in order to use
`↥(derivationLieAlgebra R A)`, whose own Lie structure is carried by the subalgebra.

The simp-normal form of the action of a derivation is the application `(D : Module.End R A) x` of
the underlying linear map: Mathlib's `LieSubalgebra.coe_bracket_of_module` and
`Module.End.lie_apply` already rewrite the Lie bracket `⁅D, x⁆` into it, and those two lemmas
together with `LieHom.lie_apply` likewise evaluate the commutator `⁅D, E⁆` of two derivations, so no
lemma of this file needs to say so.

The `_apply` and `_symm_apply` lemmas of `derivationEquivDerivationLieAlgebra` and
`derivationLieAlgebraCommutatorRingEquivLieDerivation` are proved by `rfl`, and no rewriting lemma
could replace it: those two equivalences are *defined* to be the identity on the underlying linear
map, so the right-hand side of each lemma is literally the `toFun`/`invFun` field of the structure
instance just above it.  Mathlib proves the same shape the same way (`LieEquiv.ofSubalgebras_apply`,
`LinearEquiv.lieConj_apply`).  The point of stating them is precisely that no *consumer* then has to
unfold the definition.  The parentheses in `(rfl)` are the module system's: the definitions' bodies
are not `@[expose]`d, so a bare `rfl` -- whose proof term is exported -- fails with "not a
definitional equality", while the parenthesised form elaborates inside this module, where the bodies
are visible.  By contrast `derivationLieAlgebraCongr` is *not* the identity but a composite of
`LieEquiv.ofSubalgebras` and `LinearEquiv.lieConj`, so its two lemmas are proved from those
constructions' own `apply` lemmas rather than by unfolding.

## References

* N. Jacobson, *Lie Algebras* (1962), Chapter I, §2, and Chapter VII.
-/

public section

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

section Defs

variable (R : Type u) (A : Type v) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- **The derivation Lie algebra** `Der A` of a non-unital non-associative `R`-algebra `A`: the
`R`-linear maps `D : A → A` satisfying the Leibniz rule `D (x * y) = D x * y + x * D y`, a Lie
subalgebra of `Module.End R A` under the commutator bracket. -/
def derivationLieAlgebra : LieSubalgebra R (Module.End R A) where
  carrier := {D | ∀ x y : A, D (x * y) = D x * y + x * D y}
  add_mem' hD hE x y := by
    simp only [LinearMap.add_apply, hD x y, hE x y, add_mul, mul_add]
    abel
  zero_mem' x y := by simp
  smul_mem' r _ hD x y := by
    simp only [LinearMap.smul_apply, hD x y, smul_add, smul_mul_assoc, mul_smul_comm]
  lie_mem' hD hE x y := by
    simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, hE x y, hD x y, map_add,
      hD _ y, hD x _, hE _ y, hE x _, sub_mul, mul_sub]
    abel

variable {R A}

@[simp]
theorem mem_derivationLieAlgebra {D : Module.End R A} :
    D ∈ derivationLieAlgebra R A ↔ ∀ x y : A, D (x * y) = D x * y + x * D y :=
  Iff.rfl

namespace derivationLieAlgebra

/-- **The Leibniz rule**: a derivation differentiates each factor of a product. -/
@[simp]
theorem leibniz (D : derivationLieAlgebra R A) (x y : A) :
    (D : Module.End R A) (x * y)
      = (D : Module.End R A) x * y + x * (D : Module.End R A) y :=
  D.property x y

end derivationLieAlgebra

end Defs

section Stabilizer

variable (R : Type u) {A : Type v} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

end Stabilizer

section Unital

variable {R : Type u} {A : Type v} [CommRing R] [NonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- **A derivation of a unital algebra kills the unit**: `1 = 1 * 1` forces `D 1 = D 1 + D 1`.
Only unitality is used, not associativity. -/
@[simp]
theorem derivationLieAlgebra.apply_one_eq_zero (D : derivationLieAlgebra R A) :
    (D : Module.End R A) 1 = 0 := by
  simpa using derivationLieAlgebra.leibniz D 1 1

end Unital

section Associative

variable (R : Type u) {A : Type v} [CommRing R] [Ring A] [Algebra R A]

variable {R} in
/-- **A derivation kills the scalars**: it vanishes on the image of `algebraMap`. This is the
analogue of Mathlib's `Derivation.map_algebraMap`. -/
@[simp]
theorem derivationLieAlgebra.map_algebraMap (D : derivationLieAlgebra R A) (r : R) :
    (D : Module.End R A) (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, derivationLieAlgebra.apply_one_eq_zero, smul_zero]

end Associative

section Congr

variable {R : Type u} {A : Type v} {B : Type w} [CommRing R]
  [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
  [NonUnitalNonAssocRing B] [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]

end Congr

section Commutative

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

end Commutative

section Lie

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

end Lie

end TauCeti
