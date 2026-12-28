/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Module/Submodule/OrbitRelQuotient.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The group structure on the translation orbit space of a submodule

A submodule `p` of a module `M` over a ring acts on `M` by translation, and the orbit space of this
action is the standard carrier `AddAction.orbitRel.Quotient p M` for quotients of `M` by
translations, for instance for a complex torus `E ⧸ Λ` built from a lattice `Λ` in a complex
vector space `E`. Two points lie in one orbit exactly when their difference lies in `p`, which is
also the relation defining the quotient module `M ⧸ p`; so the orbits are the fibres of any linear
map with kernel `p`.

This file transfers the additive group structure of `M ⧸ p` to the orbit space, so that the orbit
projection is additive, and records the resulting additive equivalence between the two quotients.
A semilinear map carrying `p` into a submodule `q` then induces an additive map of orbit spaces,
read through these equivalences from `Submodule.mapQ`, and a semilinear equivalence carrying `p`
onto `q` induces an additive equivalence. For lattices `L ⊆ E` and `L' ⊆ E'` in complex vector
spaces, these are the group homomorphisms and isomorphisms of complex tori `E / L → E' / L'`
underlying the holomorphic maps induced by complex linear maps preserving the lattices.

For a linear map `f : M → M₂` and a submodule `q` of `M₂`, the image `f⁻¹(q) / p` of `f⁻¹(q)` in
the orbit space contains the image of `ker f`, and the quotient of the former by the latter is
`(q ∩ range f) / (q ∩ f(p))`, which is `(q ∩ range f) / f(p)` when `f(p) ⊆ q`. For lattices
`L ⊆ E`, `L' ⊆ E'` in complex vector spaces and a complex linear map `f` with `f(L) ⊆ L'`, this is
the component group of `f⁻¹(L') / L`, the kernel of the induced homomorphism of complex tori
`E / L → E' / L'`: when `f(p) ⊆ q`, the subgroup `f⁻¹(q) / p` is exactly the kernel of the map
of orbit spaces induced by `f`.

The orbit space of translation by a product `p.prod q` on `M × M₂` is additively equivalent to
the product of the orbit spaces of `p` and `q`, compatibly with the maps induced by products of
linear maps.

## Main declarations

* `LinearMap.apply_eq_apply_iff_exists_smul_eq`: the fibres of a linear map with kernel `p` are
  the orbits of `Multiplicative p` acting by translations.
* `Submodule.orbitRelQuotientAddEquiv`: the orbit space of translation by `p` is additively
  equivalent to the quotient module `M ⧸ p`, by an equivalence sending the orbit of `x` to the
  class of `x`.
* `Submodule.orbitRelQuotient_mk_add`, `Submodule.orbitRelQuotient_mk_zero`,
  `Submodule.orbitRelQuotient_mk_neg`, `Submodule.orbitRelQuotient_mk_sub`: the orbit projection
  is additive.
* `Submodule.orbitRelQuotient_mk_eq_mk_iff`: two points have the same orbit exactly when their
  difference lies in `p`.
* `Submodule.orbitRelQuotient_mk_eq_zero_iff`: its kernel is `p`.
* `Submodule.orbitRelQuotientMkHom`: the orbit projection as an additive map.
* `LinearMap.exact_orbitRelQuotientMkHom_range`: for a linear map `f`, the sequence
  `N → M → M / range f` is exact.
* `Submodule.orbitRelQuotientMap`: the additive map of orbit spaces induced by a semilinear map
  `f` carrying `p` into `q`, functorial in `f` (`Submodule.orbitRelQuotientMap_id`,
  `Submodule.orbitRelQuotientMap_comp`).
* `Submodule.orbitRelQuotientMap_injective_iff`: the induced map is injective exactly when
  `f⁻¹(q) ≤ p`.
* `Submodule.ker_orbitRelQuotientMap`: the kernel of the induced map is the image `f⁻¹(q) / p` of
  `f⁻¹(q)`.
* `Submodule.orbitRelQuotientCongr`: the additive equivalence of orbit spaces induced by a
  semilinear equivalence `e` with `p.map e = q`.
* `Submodule.orbitRelQuotientMap_bijective_iff`: for a semilinear equivalence `e` carrying `p` into
  `q`, the induced map is bijective exactly when `e` carries `p` onto `q`.
* `Submodule.orbitRelQuotientComapQuotientEquiv`: the quotient of `f⁻¹(q) / p` by the image of
  `ker f` is additively equivalent to `(q ∩ range f) / (q ∩ f(p))`.
* `Submodule.orbitRelQuotientProdAddEquiv`: the orbit space of translation by `p.prod q` is
  additively equivalent to the product of the orbit spaces of `p` and `q`.
* `Submodule.orbitRelQuotientProdAddEquiv_orbitRelQuotientMap_prodMap`: through this
  equivalence, the map induced by `f.prodMap g` is the product of the maps induced by `f` and `g`.

## References

* Christina Birkenhake and Herbert Lange, *Complex Abelian Varieties*, second edition,
  Grundlehren der mathematischen Wissenschaften 302, Springer, 2004, Chapter 1, Section 1.2.
-/

public section

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (p : Submodule R M)

/-- Two points lie in one orbit of translation by a submodule `p` exactly when their difference
lies in `p`. -/
theorem Submodule.orbitRel_apply_iff_sub_mem {x y : M} :
    AddAction.orbitRel p M x y ↔ x - y ∈ p :=
  (QuotientAddGroup.rightRel_apply (s := p.toAddSubgroup)).trans <| by
    rw [← sub_eq_add_neg]; exact sub_mem_comm_iff

/-- The additive group structure on the orbit space of translation by `p`, transferred from the
quotient module `M ⧸ p`, which is the same quotient of `M`. -/
instance Submodule.instAddCommGroupOrbitRelQuotient :
    AddCommGroup (AddAction.orbitRel.Quotient p M) :=
  Equiv.addCommGroup (β := M ⧸ p) <|
    Quotient.congrRight fun _ _ ↦ p.orbitRel_apply_iff_sub_mem.trans p.quotientRel_def.symm

/-- The orbit space of translation by `p` is additively equivalent to the quotient module
`M ⧸ p`, by an equivalence sending the orbit of `x` to the class of `x`. -/
def Submodule.orbitRelQuotientAddEquiv : AddAction.orbitRel.Quotient p M ≃+ M ⧸ p :=
  Equiv.addEquiv (β := M ⧸ p) <|
    Quotient.congrRight fun _ _ ↦ p.orbitRel_apply_iff_sub_mem.trans p.quotientRel_def.symm

/-- `Submodule.orbitRelQuotientAddEquiv` sends the orbit of `x` to the class of `x`. -/
@[simp]
theorem Submodule.orbitRelQuotientAddEquiv_mk (x : M) :
    p.orbitRelQuotientAddEquiv (_root_.Quotient.mk (AddAction.orbitRel p M) x) =
      Submodule.Quotient.mk x :=
  (rfl)

/-- The orbit projection for translation by `p` is additive. -/
@[simp]
theorem Submodule.orbitRelQuotient_mk_add (x y : M) :
    _root_.Quotient.mk (AddAction.orbitRel p M) (x + y) =
      _root_.Quotient.mk (AddAction.orbitRel p M) x +
        _root_.Quotient.mk (AddAction.orbitRel p M) y :=
  p.orbitRelQuotientAddEquiv.injective <| by simp

section Map

variable {R₂ M₂ : Type*} [Ring R₂] [AddCommGroup M₂] [Module R₂ M₂] (q : Submodule R₂ M₂)
  {τ₁₂ : R →+* R₂}

variable {σ₁₂ : R →+* R₂} {σ₂₁ : R₂ →+* R} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]

end Map

section Preimage

variable {M₂ : Type*} [AddCommGroup M₂] [Module R M₂] (q : Submodule R M₂) (f : M →ₗ[R] M₂)

end Preimage

section Prod

variable {M₂ : Type*} [AddCommGroup M₂] [Module R M₂] (q : Submodule R M₂)

end Prod
