/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/CategoryTheory/Subfunctor/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.Tactic.DSimpPercent

/-!
# The distributive lattice of subfunctors, and restriction along a functor

The subfunctors of a functor `F : C ⥤ Type w` form a distributive lattice, since their suprema
and infima are computed objectwise as unions and intersections of sets. The inclusions of nested
subfunctors compose (`CategoryTheory.Subfunctor.homOfLe_comp_homOfLe`).

A subfunctor `U` of `F` restricts along a functor `φ : C' ⥤ C` to the subfunctor
`CategoryTheory.Subfunctor.whiskerLeft φ U` of `φ ⋙ F`, with values `U(φ c')`.

Given a natural transformation `q : L ⟶ E` of `Type`-valued functors,
`CategoryTheory.Subfunctor.graph q` is the graph subfunctor of `E ⊗ L` consisting of pairs
`(e, l)` with `q.app A l = e`, used as a witness relation for `CategoryTheory.Witnessed`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/Etale/Basic.lean` (declaration `CategoryTheory.Subfunctor.whisker`); Apache
  2.0, Copyright 2026 Anthropic, PBC. `CategoryTheory.Subfunctor.whiskerLeft` is adapted from it.
-/

public section

namespace CategoryTheory.Subfunctor

variable {C : Type*} [Category* C] {F : C ⥤ Type*}

/-- The subfunctors of a functor form a distributive lattice: suprema and infima are computed
objectwise as unions and intersections. -/
instance instDistribLattice : DistribLattice (Subfunctor F) :=
  DistribLattice.ofInfSupLe fun _ _ _ _ ↦ (inf_sup_left (α := Set _) _ _ _).le

section Graph

universe w

open MonoidalCategory

end Graph

end CategoryTheory.Subfunctor
