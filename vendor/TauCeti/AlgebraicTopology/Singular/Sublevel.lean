/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/Sublevel.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.AlgebraicTopology.Singular.Empty
public import TauCeti.Topology.Order.Sublevel
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.Algebra.Homology.HomotopyCategory.SpectralObject
public import Mathlib.Algebra.Homology.SpectralObject.FirstPage
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Filtration.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import TauCeti.Algebra.Category.ModuleCat.Finrank
public import TauCeti.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Homology.Homotopy
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicTopology.Singular.Triple.Finrank
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# Singular homology of a sublevel pair covering the whole space

Let `f : X → β` be any function to a preorder. If `a < f ≤ b` everywhere, the sublevel pair
`TauCeti.sublevelPair f : ({f ≤ b}, {f ≤ a})` is `(X, ∅)`, so its relative singular homology is
the singular homology of `X` (`TauCeti.singularHomologyIsoSublevelPair`). No continuity
or regularity of `f` is needed. Since the subspace is empty, the comparison is the quotient map
`TopPair.singularHomologyπ`, an isomorphism by `TauCeti.AlgebraicTopology.Singular.Empty`.
Similarly, if `f ≤ b` everywhere and the sublevel `{f ≤ a}` is contractible (hence nonempty), the
pair is `(X, {f ≤ a})` and its relative homology is the homology of `X` in positive degrees
(`TauCeti.singularHomologyIsoSublevelPairOfContractibleSpace`). This reads the homology of `X` off
the band above a contractible sublevel, as for the height function on a sphere, whose nonempty
sublevels below the maximum (`-1 ≤ a < 1`) are contractible.

Consequently the homology of `X` is controlled by any finite filtration of `X` by sublevels. Let
`s 0 ≤ s 1 ≤ ⋯ ≤ s (N + 1)` with `s 0 < f ≤ s (N + 1)` everywhere, let `V` be a module over a
noetherian ring `k` with the rank–nullity property, such as a division ring or `ℤ`, and suppose
that every step `Hᵢ({f ≤ s (j + 1)}, {f ≤ s j}; V)` is finitely generated. Write
`bᵢ = rank Hᵢ(X; V)` and `cᵢ = ∑ⱼ rank Hᵢ({f ≤ s (j + 1)}, {f ≤ s j}; V)`.
Then `b` and `c` satisfy the Morse inequalities: `bᵢ ≤ cᵢ`
(`TauCeti.finrank_singularHomology_le_sum_sublevelPair`),
`bₙ - bₙ₋₁ + ⋯ ± b₀ ≤ cₙ - cₙ₋₁ + ⋯ ± c₀`
(`TauCeti.sum_range_neg_one_pow_mul_finrank_singularHomology_le_sum_sublevelPair`), Euler's
equality and the polynomial identity `∑ᵢ₌₀ⁿ cᵢ tⁱ = ∑ᵢ₌₀ⁿ bᵢ tⁱ + (1 + t) Q(t)`, with `Q` having
natural number coefficients, when no step has homology in degree `n + 1`
(`TauCeti.sum_range_neg_one_pow_mul_finrank_singularHomology_eq_sum_sublevelPair` and
`TauCeti.exists_sum_range_monomial_sum_sublevelPair_eq_add_mul`), and the
lacunary principle `b = c` when of any two consecutive `cᵢ` one vanishes
(`TauCeti.finrank_singularHomology_eq_sum_sublevelPair`). These are the filtration statements of
`TauCeti.AlgebraicTopology.Singular.FilteredSpace.Finrank` for the sublevels, read through the
identification above.

The same subadditivity holds along a single triple of sublevels `{f ≤ a} ⊆ {f ≤ m} ⊆ {f ≤ b}`,
for ranks over any noetherian ring with the rank-nullity property, such as `ℤ`: if the relative
homology of `({f ≤ m}, {f ≤ a})` and of `({f ≤ b}, {f ≤ m})` is finitely generated and satisfies
the strong inequalities against counts `c₁` and `c₂`, then that of `({f ≤ b}, {f ≤ a})` is finitely
generated and satisfies them against `c₁ + c₂`
(`TauCeti.finite_and_sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_add`).
This is the step along triples of levels of the induction over the critical values of a band.

With coefficients in any abelian category, for instance over `ℤ`, the homology of `X` is
controlled modulo a Serre class: if every step `Hₙ({f ≤ s (j + 1)}, {f ≤ s j})` lies in a Serre
class, such as the torsion groups or the zero objects, so does `Hₙ(X)`
(`TauCeti.prop_singularHomology_of_forall_prop_sublevelPair`).

When `f` is a smooth function on a compact manifold cut at regular values between its critical
values, each step is the relative homology of one critical level, which does not depend on the
cut (`TauCeti.singularHomologySublevelPairIsoOfCriticalValue`). For a Morse function it is free on
the critical points of the level
(`TauCeti.IsMorse.nonempty_singularHomology_sublevelPair_iso_sigma`), which gives the Morse
inequalities. For a Morse–Bott function, Bott's attachment theorem identifies
it with the homology of the critical submanifolds of the level, shifted by their indices and with
coefficients twisted by the orientations of their negative normal bundles; the statements here then
become the Morse–Bott inequalities.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 5.
* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248--261.
-/

public section

noncomputable section

open CategoryTheory Limits Module Set
open Polynomial (monomial)
open scoped Polynomial

universe u v w

namespace TauCeti

variable {X : Type u} [TopologicalSpace X] {β : Type*} [Preorder β] {f : X → β} {a b : β}
  {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]

/-- If `a < f` everywhere, the subspace `{f ≤ a}` is empty, so the quotient map from the homology of
`{f ≤ b}` to the relative homology of the sublevel pair is an isomorphism. -/
private theorem isIso_singularHomologyπ_sublevelPair (hab : a ≤ b) (ha : ∀ x, a < f x) (R : C)
    (n : ℕ) : IsIso ((sublevelPair f hab).singularHomologyπ R n) := by
  have : IsEmpty (sublevelPair f hab).snd := ⟨fun (x : {x : X | f x ≤ a}) ↦
      (ha x).not_ge x.property⟩
  infer_instance

/-- **The sublevel pair of a band covering `X`.** If `a < f ≤ b` everywhere, the relative singular
homology of `({f ≤ b}, {f ≤ a}) = (X, ∅)` is the singular homology of `X`. The isomorphism is the
map induced by the homeomorphism `X ≃ {f ≤ b}`, followed by the quotient map
`TopPair.singularHomologyπ`
(`TauCeti.singularHomologyπ_comp_singularHomologyIsoSublevelPair_inv`). -/
def singularHomologyIsoSublevelPair (hab : a ≤ b) (ha : ∀ x, a < f x) (hb : ∀ x, f x ≤ b)
    (R : C) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj (TopCat.of X) ≅
      (sublevelPair f hab).singularHomology R n :=
  ((AlgebraicTopology.singularHomologyFunctor C n).obj R).mapIso
    (TopCat.isoOfHomeo ((Homeomorph.setCongr (eq_univ_of_forall hb)).trans
      (Homeomorph.Set.univ X))).symm ≪≫
    @asIso _ _ _ _ _ (isIso_singularHomologyπ_sublevelPair hab ha R n)

section Contractible

variable {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A]

end Contractible

/-! ### Triples of sublevels -/

variable {k : Type*} [Ring k] [IsNoetherianRing k] [HasRankNullity.{u} k] (V : ModuleCat.{u} k) in
/-- **The strong inequalities along a triple of sublevels.** Let `k` be a noetherian ring with the
rank-nullity property, such as a division ring or `ℤ`. If the relative homology of
`({f ≤ m}, {f ≤ a})` and of `({f ≤ b}, {f ≤ m})` with coefficients `V` is finitely generated in
every degree and its ranks satisfy the strong inequalities against counts `c₁` and `c₂`, then that
of `({f ≤ b}, {f ≤ a})` is finitely generated and satisfies them against `c₁ + c₂`: by the long
exact sequence of the triple, the alternating sums of ranks are subadditive. This is the step along
triples of levels of the induction over the critical values of a band, for Morse and Morse–Bott
functions alike. -/
theorem finite_and_sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_add
    {m : β} (ham : a ≤ m) (hmb : m ≤ b) {c₁ c₂ : ℕ → ℤ}
    (h₁ : ∀ n, Module.Finite k ((sublevelPair f ham).singularHomology V n : ModuleCat k) ∧
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) *
          finrank k ((sublevelPair f ham).singularHomology V i : ModuleCat k) ≤
        ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) * c₁ i)
    (h₂ : ∀ n, Module.Finite k ((sublevelPair f hmb).singularHomology V n : ModuleCat k) ∧
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) *
          finrank k ((sublevelPair f hmb).singularHomology V i : ModuleCat k) ≤
        ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) * c₂ i) (n : ℕ) :
    Module.Finite k ((sublevelPair f (ham.trans hmb)).singularHomology V n : ModuleCat k) ∧
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) *
          finrank k ((sublevelPair f (ham.trans hmb)).singularHomology V i : ModuleCat k) ≤
        ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) * (c₁ i + c₂ i) := by
  let T := TopTriple.ofInclusions (X := TopCat.of X) (sublevel_mono f ham) (sublevel_mono f hmb)
  have : ∀ n, Module.Finite k ((TopTriple.innerPair.obj T).singularHomology V n : ModuleCat k) :=
    fun n ↦ (h₁ n).1
  have : ∀ n, Module.Finite k ((TopTriple.outerPair.obj T).singularHomology V n : ModuleCat k) :=
    fun n ↦ (h₂ n).1
  refine ⟨T.finite_singularHomology_totalPair V n, ?_⟩
  refine (T.sum_range_neg_one_pow_mul_finrank_singularHomology_totalPair_le V n
    (fun i _ ↦ (h₁ i).1) (fun i _ ↦ (h₂ i).1)).trans ?_
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (h₁ n).2 (h₂ n).2

/-! ### The Morse inequalities of a sublevel filtration -/

section Filtration

variable {s : ℕ → β} (hs : Monotone s) {N : ℕ} (hs₀ : ∀ x, s 0 < f x) (hsN : ∀ x, f x ≤ s (N + 1))
  {k : Type*} [Ring k] [IsNoetherianRing k] [HasRankNullity.{u} k] (V : ModuleCat.{u} k)

include hs₀ hsN

end Filtration

end TauCeti
