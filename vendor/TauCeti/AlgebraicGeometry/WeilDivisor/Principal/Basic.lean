/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicGeometry/WeilDivisor/Principal/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel

/-!
# Principal divisors and the divisor class group of an order system

This file adds, on top of the formal Weil divisor group, **principal divisors**, the **divisor class
group** `Cl(X)`, and the abstract degree-zero subgroup `Pic⁰`.

The geometric input is packaged as an `OrderSystem`: a family of `ℤ`-valued order-of-vanishing
homomorphisms `ord x : G →+ ℤ` indexed by the points `X`, with the finiteness condition that
each `g : G` has nonzero order at only finitely many points. Instantiating `G` with
`Additive Kˣ` for the multiplicative group of a function field, `ord x` is the order of
vanishing `ord_x(f)` of a rational function `f` at the point `x`, and the principal divisor of
`f` is the finite formal sum `Σ_x ord_x(f) · [x]`. The finiteness condition is exactly the
statement that a rational function has zeros and poles at only finitely many points.

From this data we build:

* `OrderSystem.principalDivisor`, the principal divisor of a function, as a homomorphism
  `G →+ WeilDivisor X`;
* `OrderSystem.principalSubgroup`, the subgroup of principal divisors, and
  `OrderSystem.LinearlyEquivalent`, the equivalence relation "differ by a principal divisor";
* `OrderSystem.ClassGroup`, the divisor class group `WeilDivisor X ⧸ principal`, with its
  quotient map `OrderSystem.divisorClass` and the characterization of equal classes;
* `OrderSystem.weightedDegreeClass` and `OrderSystem.picZero`: when principal divisors have
  weighted degree zero (the geometric fact that a rational function has as many zeros as poles,
  counted with residue-field degrees on a curve over a non-algebraically-closed field, recorded
  here as the hypothesis `IsWeightedDegreeZero`), the weighted degree descends to the class
  group, and `Pic⁰` is the kernel of that descended weighted degree.

The abstract `Pic⁰` is the kernel of the degree, with the geometric degree supplied as a weight.
This file builds only the divisor-class side `Cl(X)` of the comparison `Cl(X) ≅ Pic X`: the Picard
group and the equivalence to it are not constructed here. Nor are the geometric `ord_x`
(residue-field valuations of a function field) and the proof that a principal divisor has weighted
degree zero; both are abstracted to the data of an `OrderSystem`, a weight function, and the
predicate `IsWeightedDegreeZero`.

No external mathematics is vendored. This reuses Tau Ceti's `WeilDivisor` API and Mathlib's
`Finsupp.ofSupportFinite` (to assemble a finitely supported function from coordinatewise data) and
`QuotientAddGroup` quotient machinery.
-/

public section

namespace TauCeti

namespace AlgebraicGeometry

namespace WeilDivisor

/-- An *order system* on a type of points `X` with values in a group `G`: a family of
`ℤ`-valued homomorphisms `ord x : G →+ ℤ`, the orders of vanishing at each point, such that
every `g : G` vanishes to nonzero order at only finitely many points.

Instantiate `G` with `Additive Kˣ` for the multiplicative group of a function field `K`: then
`ord x` is the order of vanishing `ord_x(f)` of a rational function at the point `x`, and the
finiteness condition records that a rational function has zeros and poles at only finitely many
points. The principal divisor of `f` is `Σ_x ord_x(f) · [x]`. -/
structure OrderSystem (X G : Type*) [AddCommGroup G] where
  /-- The order of vanishing at each point, as a homomorphism `G →+ ℤ`. -/
  ord : X → G →+ ℤ
  /-- Each group element has nonzero order at only finitely many points. -/
  finite_support : ∀ g, (Function.support fun x => ord x g).Finite

namespace OrderSystem

variable {X G : Type*} [AddCommGroup G] (S : OrderSystem X G)

/-- The principal divisor `Σ_x ord_x(g) · [x]` attached to `g : G`, as a homomorphism
`G →+ WeilDivisor X`. -/
noncomputable def principalDivisor : G →+ WeilDivisor X where
  toFun g := Finsupp.ofSupportFinite (fun x => S.ord x g) (S.finite_support g)
  map_zero' := by ext x; simp [coeff, Finsupp.ofSupportFinite_coe]
  map_add' g₁ g₂ := by ext x; simp [coeff, Finsupp.ofSupportFinite_coe]

@[simp]
lemma coeff_principalDivisor (g : G) (x : X) :
    coeff (S.principalDivisor g) x = S.ord x g := by
  rw [principalDivisor, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff, Finsupp.ofSupportFinite_coe]

/-- The subgroup of principal divisors. -/
noncomputable def principalSubgroup : AddSubgroup (WeilDivisor X) :=
  S.principalDivisor.range

lemma mem_principalSubgroup {D : WeilDivisor X} :
    D ∈ S.principalSubgroup ↔ ∃ g, S.principalDivisor g = D :=
  AddMonoidHom.mem_range

/-- The *divisor class group* `Cl(X) = WeilDivisor X ⧸ (principal divisors)` of an order
system `S`. -/
abbrev ClassGroup : Type _ :=
  WeilDivisor X ⧸ S.principalSubgroup

/-- The divisor class of a Weil divisor in the divisor class group. -/
noncomputable def divisorClass : WeilDivisor X →+ S.ClassGroup :=
  QuotientAddGroup.mk' S.principalSubgroup

/-- The divisor-class map is the canonical additive quotient projection
`WeilDivisor X → Cl(X)`. This is the definitional equation, exposed so that downstream files can
rewrite between `divisorClass` and `QuotientAddGroup.mk'`. -/
lemma divisorClass_eq_mk' (D : WeilDivisor X) :
    S.divisorClass D = QuotientAddGroup.mk' S.principalSubgroup D := by
  unfold OrderSystem.divisorClass
  rfl

/-- Two Weil divisors are *linearly equivalent* with respect to `S` when they have the same
divisor class, that is, when their difference is a principal divisor
(`linearlyEquivalent_iff`). -/
def LinearlyEquivalent (D E : WeilDivisor X) : Prop :=
  S.divisorClass D = S.divisorClass E

/-- Two Weil divisors have the same divisor class exactly when they are linearly equivalent,
that is, when their difference is a principal divisor. -/
lemma divisorClass_eq_iff {D E : WeilDivisor X} :
    S.divisorClass D = S.divisorClass E ↔ S.LinearlyEquivalent D E :=
  Iff.rfl

lemma linearlyEquivalent_iff {D E : WeilDivisor X} :
    S.LinearlyEquivalent D E ↔ D - E ∈ S.principalSubgroup := by
  rw [LinearlyEquivalent, divisorClass_eq_mk', divisorClass_eq_mk', QuotientAddGroup.mk'_apply,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_iff_sub_mem]

variable {S}

variable (S)

/-- Two Weil divisors are linearly equivalent exactly when their difference is the principal
divisor of some `g : G`. This is the direct introduction/elimination form of
`LinearlyEquivalent`, exposing the witnessing function. -/
lemma linearlyEquivalent_iff_exists_principalDivisor {D E : WeilDivisor X} :
    S.LinearlyEquivalent D E ↔ ∃ g, S.principalDivisor g = D - E :=
  S.linearlyEquivalent_iff.trans S.mem_principalSubgroup

/-- An order system has *weighted-degree-zero principal divisors* for a weight `w : X → ℤ` when
every principal divisor has weighted degree zero.

For a smooth proper curve over a field `k`, the intended weight is the residue-field degree
`x ↦ [κ(x) : k]`; this is the geometric fact that a rational function has as many zeros as
poles, counted with residue-field degrees. -/
@[expose] def IsWeightedDegreeZero (w : X → ℤ) : Prop :=
  ∀ g, weightedDegree w (S.principalDivisor g) = 0

variable {S}

lemma IsWeightedDegreeZero.principalSubgroup_le_weightedDegree_ker {w : X → ℤ}
    (h : S.IsWeightedDegreeZero w) :
    S.principalSubgroup ≤ (weightedDegree w : WeilDivisor X →+ ℤ).ker := by
  rintro D ⟨g, rfl⟩
  rw [AddMonoidHom.mem_ker]
  exact h g

/-- When principal divisors have weighted degree zero, the weighted degree map descends to the
divisor class group: linearly equivalent divisors have the same weighted degree. -/
noncomputable def weightedDegreeClass (w : X → ℤ) (h : S.IsWeightedDegreeZero w) :
    S.ClassGroup →+ ℤ :=
  QuotientAddGroup.lift S.principalSubgroup (weightedDegree w)
    h.principalSubgroup_le_weightedDegree_ker

@[simp]
lemma weightedDegreeClass_divisorClass (w : X → ℤ) (h : S.IsWeightedDegreeZero w)
    (D : WeilDivisor X) :
    weightedDegreeClass w h (S.divisorClass D) = weightedDegree w D :=
  QuotientAddGroup.lift_mk' S.principalSubgroup h.principalSubgroup_le_weightedDegree_ker D

/-- An order system has *unweighted-degree-zero principal divisors* when every principal
divisor has unweighted degree zero. This is the specialization of `IsWeightedDegreeZero` to the
constant weight `1`, appropriate for the algebraically closed/unweighted formal setting. -/
@[expose] def IsUnweightedDegreeZero : Prop :=
  S.IsWeightedDegreeZero fun _ => (1 : ℤ)

/-- The unweighted degree map on divisor classes, for the algebraically closed/unweighted
specialization: the descended degree `weightedDegreeClass` at the constant weight `1`. For
curves over a general field, use `weightedDegreeClass`. -/
@[expose]
noncomputable def unweightedDegreeClass (h : S.IsUnweightedDegreeZero) : S.ClassGroup →+ ℤ :=
  weightedDegreeClass (fun _ => (1 : ℤ)) h

@[simp]
lemma unweightedDegreeClass_divisorClass (h : S.IsUnweightedDegreeZero) (D : WeilDivisor X) :
    unweightedDegreeClass h (S.divisorClass D) = degree D := by
  exact (weightedDegreeClass_divisorClass (S := S) (fun _ => 1) h D).trans
    (weightedDegree_one_eq_degree D)

end OrderSystem

end WeilDivisor

end AlgebraicGeometry

end TauCeti
