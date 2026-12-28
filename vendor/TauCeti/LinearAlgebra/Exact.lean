/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/LinearAlgebra/Exact.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod
public import TauCeti.LinearAlgebra.Dimension.RankNullity

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Exact sequences of linear maps

An injective exact pair identifies the source with the kernel of the second map via
`Function.Exact.linearEquivOfInjective`, with simp formulas for both directions. A scalar killing
the target of an exact pair kills the cokernel of its first map (`Function.Exact.smul_mem_range`).

This file records elementary constructions and consequences for exact pairs of linear maps,
including the exactness of `U' → V → B × A` built from two exact stages `U' → U → B` and
`U → V → A` (`Function.Exact.comp_prod`, with `LinearMap.surjective_prod_of_comp_eq_zero`), the
exactness of products with an identity factor (`Function.Exact.prodMap_id_comp_fst`,
`Function.Exact.id_prodMap_comp_snd`), the left exactness of `Hom` over a noncommutative ring
(`Function.Exact.lcomp_of_surjective`), its covariant counterpart
(`Function.Exact.compRight_of_injective`), the exactness of transposition over a field
(`Function.Exact.dualMap`), the generators and relations of an extension
(`Function.Exact.surjective_coprod`, `TauCeti.ker_coprod_eq_map_prod_top`), the horseshoe step
`TauCeti.exists_surjective_ker_exact`, the short exact sequence of kernels
`TauCeti.exact_ker_comp` attached to a surjection and a further map, the exact sequence
`G ⊓ P → G → G ⧸ (G ⊓ P)` for submodules `G` and `P`
(`Submodule.exists_exact_codRestrict_mkQ`), the short exact sequence `0 → ker f → M → range f → 0`
of a linear map (`LinearMap.exact_subtype_rangeRestrict`), which splits when `range f` is
projective (`LinearMap.exists_leftInverse_subtype_ker_of_projective_range`,
`LinearMap.projective_iff_projective_ker_of_projective_range`), the isomorphisms on
kernels and cokernels induced by a map of two-term complexes whose cone `K₀ → C₀ × K₁ → C₁` is
short exact (`Function.Exact.bijective_restrict_ker_of_prod_coprod`,
`Function.Exact.bijective_mapQ_range_of_prod_coprod`), the exact sequence
`0 → ker f → ker (g ∘ f) → ker g → coker f → coker (g ∘ f) → coker g → 0` of a composition, with
middle maps `LinearMap.kerCompToKer`, `LinearMap.kerToCoker` and `LinearMap.cokerToCokerComp`
(`LinearMap.exact_kerCompToKer_kerToCoker` and its neighbours), with
`LinearMap.surjective_kerCompToKer` when `f` is onto, the dimension counts along it
(`LinearMap.finrank_ker_comp_eq_finrank_ker_add` and its neighbours) and the compatibilities between
the sequences of the composites of three maps (`LinearMap.kerToCoker_comp_kerCompToKer` and its
neighbours), the exact sequence
`0 → ker (f, g) → ker g → N → 0` of a map `(f, g) : M → N × P` onto its target
(`LinearMap.exact_inclusion_ker_prod`, `LinearMap.surjective_comp_subtype_ker`), with the
resulting dimension counts `LinearMap.finrank_ker_comp_of_surjective` and
`LinearMap.finrank_ker_eq_of_surjective_prod`, the dimension
`dim X + dim Y - dim T` of the transverse fibre product `{(ξ, η) | α ξ = β η}` of `α : X → T` and
`β : Y → T` (`LinearMap.finrank_ker_coprod_neg_add`, and `LinearMap.finrank_ker_coprod_neg` in
terms of given dimensions), the dimension of the homology of a complex of
finite-dimensional vector spaces in terms of the two cokernels
(`LinearMap.finrank_map_mkQ_ker_add_finrank`), and the vanishing of the alternating sum of
ranks along a long exact sequence of finitely generated modules of the shape produced by a homology
theory,

```text
⋯ ⟶ Aₙ ⟶ Bₙ ⟶ Cₙ ⟶ Aₙ₋₁ ⟶ ⋯ ⟶ A₀ ⟶ B₀ ⟶ C₀ ⟶ 0,
```

(`TauCeti.finsum_neg_one_pow_finrank_eq_zero_of_exact`).  Mathlib's
`Module.sum_neg_one_pow_finrank_eq_zero_of_exact` treats a finite exact sequence indexed by
`Fin (n + 2)` with a single family of spaces; the long exact sequences of homology theories are
instead indexed by `ℕ` with three families of spaces, which is the form taken here. The ring
needs `StrongRankCondition` and the rank–nullity property (`HasRankNullity`), so this holds over a
division ring and over a commutative domain such as `ℤ`, where the rank of a finitely generated
abelian group is the rank of its free part. Its degreewise step is
`Function.Exact.finrank_eq_finrank_range_add_finrank_range`: in an exact pair `A → B → C` with `A`
and `C` finitely generated, the rank of `B` is the sum of the ranks of the two images.

For four consecutive maps, `LinearMap.finrank_sub_finrank_sub_finrank_of_exact` gives the
alternating dimension difference with endpoint kernel corrections.

A short exact sequence `0 → K → X → Y → 0` with `Y` projective splits as `X ≃ K × Y`
(`Function.Exact.exists_linearEquiv_prod_of_projective`).

For an exact augmented sequence with one family of modules over such a ring,
`TauCeti.sum_range_neg_one_pow_finrank_eq_add_of_exact` records the finite alternating sum
with its final image correction. It applies even when the full resolution is unbounded.
-/

public section

namespace Function.Exact

section ProdMapId

variable {R U V W Z : Type*} [Semiring R] [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W]
  [AddCommMonoid Z] [Module R U] [Module R V] [Module R W] [Module R Z]
  {f : U →ₗ[R] V} {g : V →ₗ[R] W}

end ProdMapId

section Semiring

variable {R M N P : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P}

/-- If `M --f--> N --g--> P` is exact at `N`, then so is `M --f--> N --g--> range g`, with `g`
corestricted to its range. When `f` is injective, `0 → M → N → range g → 0` is then a short exact
sequence. -/
theorem rangeRestrict (h : Exact f g) : Exact f g.rangeRestrict := fun x ↦ by
  rw [← h x, ← Subtype.coe_inj]
  simp

end Semiring

section TwoTermComplex

open LinearMap

variable {R : Type*} [Ring R] {K₀ K₁ C₀ C₁ : Type*} [AddCommGroup K₀] [Module R K₀]
  [AddCommGroup K₁] [Module R K₁] [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
  {α₀ : K₀ →ₗ[R] C₀} {δ : K₀ →ₗ[R] K₁} {d : C₀ →ₗ[R] C₁} {α₁ : K₁ →ₗ[R] C₁}

end TwoTermComplex

universe v in
/-- In an exact pair `A → B → C` of modules over a ring with `StrongRankCondition` and
`HasRankNullity`, with `A` and `C` finitely generated, the rank of `B` is the sum of the ranks of
the two images. Compare `LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact`, which
assumes instead that `B` is finite-dimensional over a division ring. -/
theorem finrank_eq_finrank_range_add_finrank_range {k A C : Type*} {B : Type v} [Ring k]
    [StrongRankCondition k] [HasRankNullity.{v} k] [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup C] [Module k C] [Module.Finite k A] [Module.Finite k C]
    {f : A →ₗ[k] B} {g : B →ₗ[k] C} (h : Exact f g) :
    Module.finrank k B =
      Module.finrank k (LinearMap.range f) + Module.finrank k (LinearMap.range g) := by
  have : Module.Finite k (LinearMap.ker g) := h.linearMap_ker_eq ▸ inferInstance
  rw [← g.finrank_range_add_finrank_ker_of_finite_ker, h.linearMap_ker_eq, add_comm]

section Projective

variable {R K X Y : Type*} [Semiring R] [AddCommGroup K] [Module R K] [AddCommGroup X]
  [Module R X] [AddCommGroup Y] [Module R Y] [Module.Projective R Y] {f : K →ₗ[R] X}
  {g : X →ₗ[R] Y}

end Projective

end Function.Exact

namespace Submodule

open LinearMap

end Submodule

namespace TauCeti

section ShortExact

open LinearMap

variable {R : Type*} [Ring R] {M₁ M M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M] [Module R M] [AddCommGroup M₂] [Module R M₂]
  {P₁ P₂ Q₂ : Type*} [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₂] [Module R P₂]
  [AddCommGroup Q₂] [Module R Q₂]

end ShortExact

/-- If `M --f--> N --g--> P` is exact at `N`, `M` is finite and `P` is a Noetherian module, then
`N` is finite. For a division ring this is the finite-dimensional statement.

This is deduced from `Module.Finite.of_exact`, which asks the second map to be surjective, by
corestricting `g` to its range, a submodule of the Noetherian module `P`. -/
theorem _root_.Function.Exact.moduleFinite {R M N P : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] {f : M →ₗ[R] N}
    {g : N →ₗ[R] P} (h : Function.Exact f g) [Module.Finite R M] [IsNoetherian R P] :
    Module.Finite R N :=
  Module.Finite.of_exact h.rangeRestrict g.surjective_rangeRestrict

section AugmentedExact

open Module

universe u

variable {k : Type*} [Ring k] [StrongRankCondition k] [HasRankNullity.{u} k] {X : ℕ → Type u}
  {M : Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)] [AddCommGroup M] [Module k M]

end AugmentedExact

section LongExact

open Module

variable {k : Type*} [Ring k] [StrongRankCondition k] [HasRankNullity.{u} k] {A B C : ℕ → Type u}
  [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)]
  [∀ n, AddCommGroup (B n)] [∀ n, Module k (B n)]
  [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)]
  {f : ∀ n, A n →ₗ[k] B n} {g : ∀ n, B n →ₗ[k] C n} {δ : ∀ n, C (n + 1) →ₗ[k] A n}

/-- The terms of a long exact sequence `⋯ ⟶ Aₙ ⟶ Bₙ ⟶ Cₙ ⟶ Aₙ₋₁ ⟶ ⋯ ⟶ C₀ ⟶ 0` of modules
satisfy the truncated Euler relation: the alternating sum through degree `n` of
`rank Aᵢ - rank Bᵢ + rank Cᵢ` is, up to the sign `(-1)ⁿ`, the rank of the image of the
connecting map `Cₙ₊₁ ⟶ Aₙ` that the truncation cuts off. Only the terms `Aᵢ` and `Cᵢ` through
degree `n` need be finitely generated, and `k` needs `StrongRankCondition` and
`HasRankNullity`. -/
theorem sum_range_neg_one_pow_finrank_eq_of_exact (hfg : ∀ n, Function.Exact (f n) (g n))
    (hgδ : ∀ n, Function.Exact (g (n + 1)) (δ n)) (hδf : ∀ n, Function.Exact (δ n) (f n))
    (hg : Function.Surjective (g 0)) (n : ℕ) (hA : ∀ i ≤ n, Module.Finite k (A i))
    (hC : ∀ i ≤ n, Module.Finite k (C i)) :
    ∑ i ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ i * (finrank k (A i) - finrank k (B i) + finrank k (C i)) =
      (-1) ^ n * finrank k (LinearMap.range (δ n)) := by
  -- Rank--nullity at each map, with kernels replaced by images through exactness.
  have hA' (i : ℕ) (hi : i ≤ n) : finrank k (A i) =
      finrank k (LinearMap.range (δ i)) + finrank k (LinearMap.range (f i)) := by
    have := hA i hi
    rw [← (f i).finrank_range_add_finrank_ker, (hδf i).linearMap_ker_eq, add_comm]
  have hB (i : ℕ) (hi : i ≤ n) : finrank k (B i) =
      finrank k (LinearMap.range (f i)) + finrank k (LinearMap.range (g i)) := by
    have := hA i hi
    have := hC i hi
    exact (hfg i).finrank_eq_finrank_range_add_finrank_range
  have hC' (i : ℕ) (hi : i + 1 ≤ n) : finrank k (C (i + 1)) =
      finrank k (LinearMap.range (g (i + 1))) + finrank k (LinearMap.range (δ i)) := by
    have := hC (i + 1) hi
    rw [← (δ i).finrank_range_add_finrank_ker, (hgδ i).linearMap_ker_eq, add_comm]
  have hC₀ : finrank k (C 0) = finrank k (LinearMap.range (g 0)) := by
    rw [LinearMap.range_eq_top.2 hg, finrank_top]
  clear hA hC
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, hA' 0 le_rfl, hB 0 le_rfl, hC₀]
    push_cast
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (fun i hi ↦ hA' i (hi.trans n.le_succ))
        (fun i hi ↦ hB i (hi.trans n.le_succ)) (fun i hi ↦ hC' i (hi.trans n.le_succ)),
      hA' (n + 1) le_rfl, hB (n + 1) le_rfl, hC' n le_rfl]
    push_cast
    ring

/-- **The Euler characteristic of a long exact sequence vanishes.**  For a long exact sequence
`⋯ ⟶ Aₙ ⟶ Bₙ ⟶ Cₙ ⟶ Aₙ₋₁ ⟶ ⋯ ⟶ C₀ ⟶ 0` of finitely generated modules over a ring with the
rank–nullity property, in which only finitely many `Aₙ` have nonzero rank, the alternating sum of
`rank Aₙ - rank Bₙ + rank Cₙ` vanishes; its summands vanish in all large degrees. -/
theorem finsum_neg_one_pow_finrank_eq_zero_of_exact [∀ n, Module.Finite k (A n)]
    [∀ n, Module.Finite k (C n)] (hfg : ∀ n, Function.Exact (f n) (g n))
    (hgδ : ∀ n, Function.Exact (g (n + 1)) (δ n)) (hδf : ∀ n, Function.Exact (δ n) (f n))
    (hg : Function.Surjective (g 0)) (hA : (Function.support fun n ↦ finrank k (A n)).Finite) :
    ∑ᶠ n, (-1 : ℤ) ^ n * (finrank k (A n) - finrank k (B n) + finrank k (C n)) = 0 := by
  obtain ⟨N, hN⟩ := hA.bddAbove
  have hδ {n : ℕ} (hn : N < n) : finrank k (LinearMap.range (δ n)) = 0 :=
    Nat.eq_zero_of_le_zero <| (Submodule.finrank_le _).trans_eq <|
      by_contra fun h ↦ hn.not_ge (hN h)
  have hsum (n : ℕ) := sum_range_neg_one_pow_finrank_eq_of_exact hfg hgδ hδf hg n
    (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance)
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (N + 2)), hsum, hδ (by lia),
    Nat.cast_zero, mul_zero]
  -- In a degree `m + 1 ≥ N + 2` the summand is the difference of the truncated sums through
  -- degrees `m + 1` and `m`, both of which vanish.
  intro n hn
  by_contra h
  rw [Finset.coe_range, Set.mem_Iio, not_lt] at h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : n ≠ 0)
  have := hsum (m + 1)
  rw [Finset.sum_range_succ, hsum, hδ (by lia), hδ (by lia)] at this
  exact hn (by simpa using this)

end LongExact

end TauCeti

namespace LinearMap

section Ring

variable {R : Type*} [Ring R] {M N P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

section KerCokerComp

variable (f : M →ₗ[R] N) (g : N →ₗ[R] P)

/-! The kernel–cokernel sequences of the composites `g ∘ f`, `h ∘ (g ∘ f)`, `(h ∘ g) ∘ f` and
`h ∘ g` of three maps are related by the following compatibilities. -/

variable {Q : Type*} [AddCommGroup Q] [Module R Q] (h : P →ₗ[R] Q)

end KerCokerComp

end Ring

section DivisionRing

open Module

section ExactChain

variable {k : Type*} [DivisionRing k] {A B C D E : Type*}
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
  [AddCommGroup D] [Module k D] [AddCommGroup E] [Module k E]

/-- In an exact pair, the dimension of the middle space is the sum of the two image ranks.
Only the middle space needs to be finite-dimensional. -/
theorem finrank_eq_finrank_range_add_finrank_range_of_exact [FiniteDimensional k B]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (h : Function.Exact f g) :
    finrank k B = finrank k f.range + finrank k g.range := by
  have hr := g.finrank_range_add_finrank_ker
  rw [h.linearMap_ker_eq] at hr
  omega

end ExactChain

section KerCokerComp

/-! Dimension counts along the exact sequence
`0 → ker f → ker (g ∘ f) → ker g → coker f → coker (g ∘ f) → coker g → 0` of a composition. Each
needs only the space it computes to be finite-dimensional. -/

variable {k M N P : Type*} [DivisionRing k] [AddCommGroup M] [Module k M] [AddCommGroup N]
  [Module k N] [AddCommGroup P] [Module k P] (f : M →ₗ[k] N) (g : N →ₗ[k] P)

end KerCokerComp

end DivisionRing

end LinearMap
