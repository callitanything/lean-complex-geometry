/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/CategoryTheory/Limits/Lattice.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

/-!
# Finite products in a lattice

In a `SemilatticeInf` with `OrderTop`, Mathlib identifies the finite product of a family with the
infimum of its members (`CategoryTheory.Limits.CompleteLattice.finite_product_eq_finset_inf`),
provided the index type lies in the same universe as the lattice. This file gives the
universe-polymorphic form `finite_product_eq_finset_univ_inf`, where the finite index type `J` may
live in any universe (as for products indexed by `Fin (n + 1)` in Čech complexes).

As consequences:
* `finite_product_of_forall_finset_inf`: a property of the nonempty finite infima of a family `f`
  holds for the nonempty finite products of its members `f (a j)`.
* `ofDual_finite_product`: in `αᵒᵈ` for a `SemilatticeSup` with `OrderBot`, a finite product
  corresponds to `Finset.univ.sup`.
* `ofDual_finite_product_toDual_singleton` and `ofDual_finite_product_toDual_singleton_eq_univ_iff`:
  in `(Finset ι)ᵒᵈ` (ordered by reverse inclusion), the finite product of singletons
  `OrderDual.toDual {a j}` corresponds to `Finset.univ.image a`, which equals `Finset.univ` if and
  only if `a` is surjective.
-/

public section

universe u v w

namespace CategoryTheory.Limits.CompleteLattice

section SemilatticeInf

variable {α : Type u} [SemilatticeInf α] [OrderTop α]

/-- The finite product of a family `f : J → α` in a `SemilatticeInf` with `OrderTop` is the infimum
of its values. Unlike `finite_product_eq_finset_inf`, the index type `J` may live in any universe,
as for the products `U (a 0) × ⋯ × U (a n)` indexed by `Fin (n + 1)` in Čech complexes. -/
theorem finite_product_eq_finset_univ_inf {J : Type v} [Fintype J] (f : J → α) :
    ∏ᶜ f = Finset.univ.inf f :=
  le_antisymm
    (Finset.le_inf fun j _ ↦ leOfHom (Pi.π f j))
    (leOfHom (Pi.lift fun j ↦ homOfLE (Finset.inf_le (Finset.mem_univ j))))

end SemilatticeInf

section OrderDual

end OrderDual

end CategoryTheory.Limits.CompleteLattice
