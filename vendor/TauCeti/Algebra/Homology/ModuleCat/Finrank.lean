/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Homology/ModuleCat/Finrank.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.FiniteSupport.Defs
public import Mathlib.Data.Matrix.Composition
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Dimensions of boundaries of complexes of vector spaces

In a homological complex of modules over a ring with the strong rank condition, such as a
division ring or `ℤ`, a homology group has rank at most that of the finitely generated term it is
computed from (`HomologicalComplex.finrank_homology_le_finrank_X`), with equality, even for
complexes of modules over any ring, when the differentials into and out of that degree vanish
(`HomologicalComplex.finrank_homology_eq_finrank_X_of_d_eq_zero`); over a division ring, equality
holds exactly when they vanish (`HomologicalComplex.finrank_homology_eq_finrank_X_iff`). Over a
ring with rank--nullity, the rank of a finitely generated term is the sum of the ranks of the
boundaries, of the homology and of the image of the outgoing differential
(`HomologicalComplex.finrank_X_eq_finrank_range_add_finrank_homology_add`).
For a based homological complex over a nontrivial ring whose chain bases have finitely supported
ranks, the homology bases also have finitely supported ranks
(`HomologicalComplex.finite_homology_of_finite`).
Bases of two terms of a complex joined by a bijective differential have the same size
(`HomologicalComplex.card_eq_card_of_bijective_d`).

A chain map `f : C ⟶ D` commutes with the differentials as linear maps
(`HomologicalComplex.hom_d_comp_hom_f`). If `f` is surjective in degree `i` and injective in degree
`j`, the images of the differentials from `i` to `j` of `C` and `D` have the same rank
(`HomologicalComplex.finrank_range_d_eq_of_surjective_of_injective`). Over a division ring, if `f`
is injective in degree `j` and `D.X j` is finite-dimensional, the image for `D` has at least the
dimension of that for `C`
(`HomologicalComplex.finrank_range_d_le_finrank_range_d_of_injective`); if `f` is injective in
degree `i` and `dim Dᵢ = dim Cᵢ + 1`, it has at most one more
(`HomologicalComplex.finrank_range_d_le_finrank_range_d_add_one`).

Let `C` be a homological complex of vector spaces over a field `F`. If `C.X j` is
finite-dimensional, `C` is exact in degree `j` exactly when the dimensions of the images of the
incoming and outgoing differentials add up to the dimension of `C.X j`
(`HomologicalComplex.exactAt_iff_finrank_add_finrank`). So two such complexes whose terms in
degree `j` have the same dimension, and whose images of the differentials at `j` have the same
total dimension, are exact in degree `j` together
(`HomologicalComplex.exactAt_iff_of_finrank_range_add_eq`). The boundaries of a based complex vanish
in a degree where its basis is empty (`HomologicalComplex.finrank_range_d_eq_zero`), so for a
bounded based complex the signs `(-1) ^ (dim Bⱼ · f j)` have finite multiplicative support
(`HomologicalComplex.hasFiniteMulSupport_neg_one_pow_finrank_mul`).

Let `φ : F →+* K` be a homomorphism of fields and let `D` be a complex of vector spaces over `K`
of the same shape. If `C` and `D` have bases in which the matrices of the differentials of `D` are
the images under `φ` of those of `C`, then the images of the differentials have the same
dimensions (`HomologicalComplex.finrank_range_d_eq_of_toMatrix_eq`), since rank is invariant
under `φ` (`Matrix.rank_map`). Consequently the homology of `D` has the same dimension as that of
`C` in every degree (`HomologicalComplex.finrank_homology_eq_of_toMatrix_eq`), and `D` is acyclic
exactly when `C` is (`HomologicalComplex.acyclic_iff_of_toMatrix_eq`).

Let `L` be a field extension of `F` with an ordered `F`-basis `β a`, `a : Fin m`, let `C` be a
complex of vector spaces over `L` with bases `c i`, and let `D` be a complex of vector spaces over
`F` with bases `e i` in which the matrix of each differential is the block matrix obtained from the
matrix of the corresponding differential of `C` by replacing each entry `x` with
`Algebra.leftMulMatrix β x`; that is, `(D, e)` is the restriction of scalars of `(C, c)` to `F`,
based by the vectors `β a • c i k`. It suffices to ask this for the differentials allowed by the
shape, since the others vanish (`HomologicalComplex.toMatrix_d_eq_leftMulMatrix`, which holds over
any commutative rings). Then the boundaries of `D` have `m` times the dimension of
those of `C` (`HomologicalComplex.finrank_range_d_eq_mul_of_toMatrix_eq_leftMulMatrix`), and `D`
is acyclic exactly when `C` is (`HomologicalComplex.acyclic_iff_of_toMatrix_eq_leftMulMatrix`).
-/

public section

open CategoryTheory Module

universe u v

namespace HomologicalComplex

/-- In a degree `j` with `i = c.prev j` and `l = c.next j`, the rank of a finitely generated term
`Cⱼ` of a complex of modules is the sum of the ranks of the boundaries `Bⱼ` (the image of `Cᵢ` in
`Cⱼ`), of the homology `Hⱼ` and of the image of `Cⱼ` in `Cₗ`. The ring needs rank--nullity and the
strong rank condition, as division rings and `ℤ` have; the cycles need not be finitely generated,
only of finite rank. -/
theorem finrank_X_eq_finrank_range_add_finrank_homology_add {k : Type u} [Ring k]
    [StrongRankCondition k] [HasRankNullity.{v} k] {ι : Type*} {c : ComplexShape ι}
    (C : HomologicalComplex (ModuleCat.{v} k) c) {i j l : ι} (hi : c.prev j = i)
    (hl : c.next j = l) [Module.Finite k (C.X j)] :
    finrank k (C.X j) = finrank k (LinearMap.range (C.d i j).hom) + finrank k (C.homology j) +
      finrank k (LinearMap.range (C.d j l).hom) := by
  subst hi hl
  have h₁ := (C.d j (c.next j)).hom.finrank_range_add_finrank_ker
  -- The short complex `C.sc j` is `Cᵢ ⟶ Cⱼ ⟶ Cₗ`, with homology `Hⱼ`.
  have : Module.Finite k (C.sc j).X₂ := ‹Module.Finite k (C.X j)›
  have h₂ : finrank k (C.homology j) + finrank k (LinearMap.range (C.d (c.prev j) j).hom) =
      finrank k (LinearMap.ker (C.d j (c.next j)).hom) :=
    (C.sc j).finrank_homology_add_finrank_range_f
  omega

variable {F : Type*} [Field F] {ι : Type*} {s : ComplexShape ι}

section RingHom

variable {K : Type*} [Field K] (φ : F →+* K) {C : HomologicalComplex (ModuleCat F) s}
  {D : HomologicalComplex (ModuleCat K) s} {κ : ι → Type*} [∀ i, Fintype (κ i)]
  [∀ i, DecidableEq (κ i)] {c : ∀ i, Basis (κ i) F (C.X i)} {e : ∀ i, Basis (κ i) K (D.X i)}

end RingHom

section BlockMatrix

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {m : ℕ} {β : Basis (Fin m) A B}
  {C : HomologicalComplex (ModuleCat B) s} {D : HomologicalComplex (ModuleCat A) s} {n : ι → ℕ}
  {c : ∀ i, Basis (Fin (n i)) B (C.X i)} {e : ∀ i, Basis (Fin (n i * m)) A (D.X i)}

end BlockMatrix

section RestrictScalars

open scoped ModuleCat.Algebra

variable {L : Type*} [Field L] [Algebra F L] {m : ℕ} (β : Basis (Fin m) F L)
  {C : HomologicalComplex (ModuleCat L) s} {D : HomologicalComplex (ModuleCat F) s} {n : ι → ℕ}
  {c : ∀ i, Basis (Fin (n i)) L (C.X i)} {e : ∀ i, Basis (Fin (n i * m)) F (D.X i)}

end RestrictScalars

end HomologicalComplex
