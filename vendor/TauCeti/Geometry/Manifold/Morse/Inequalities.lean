/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Morse/Inequalities.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Singular.Sublevel
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Count
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Algebra.Homology.EulerCharacteristic.MorseInequalities
import TauCeti.Geometry.Manifold.Morse.Cell.Homology
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Band
import TauCeti.Geometry.Manifold.Morse.Deformation.Homology

/-!
# The Morse inequalities

Let `f` be a Morse function on a boundaryless finite-dimensional manifold `M`, let `V` be a
finitely generated module over a noetherian ring `k` with rank--nullity, such as a division ring
or `ℤ`, and write `M_a = {f ≤ a}`. Let `a ≤ b` be values of `f` at no critical point, with compact
band `f⁻¹[a, b]`. Write `bᵢ = rank Hᵢ(M_b, M_a; V)` for the ranks (`Module.finrank`) of relative
singular homology, and `cᵢ` for the number of critical points of index `i` with value in
`(a, b]`. Then, for every `n`:

* `Hₙ(M_b, M_a; V)` is finitely generated, and `bₙ ≤ cₙ rank V` (the weak Morse inequalities);
* `bₙ - bₙ₋₁ + ⋯ ± b₀ ≤ (cₙ - cₙ₋₁ + ⋯ ± c₀) rank V` (the strong Morse inequalities);
* if `n ≥ dim M`, then `∑ᵢ₌₀ⁿ (-1)ⁱ bᵢ = (∑ᵢ₌₀ⁿ (-1)ⁱ cᵢ) rank V` (Euler's equality);
* if `n ≥ dim M`, then `∑ᵢ₌₀ⁿ cᵢ rank V · tⁱ = ∑ᵢ₌₀ⁿ bᵢ tⁱ + (1 + t) Q(t)` for a polynomial `Q` with
  natural number coefficients, the coefficient of `tⁱ` being the gap in the `i`-th strong
  inequality (the Morse polynomial identity);
* `b₀ + ⋯ + bₙ` is at most `rank V` times the number of critical points with values in `(a, b]`;
* if no two of these critical points have indices differing by one, then `bₙ = cₙ rank V` (the
  lacunary principle).

The band `W = f⁻¹[a, b]` is then a compact cobordism from the level `f⁻¹(a)` to the level
`f⁻¹(b)`, and the inclusion of pairs `(W, f⁻¹(a)) ⟶ (M_b, M_a)` induces isomorphisms on relative
homology (`TauCeti.isIso_singularHomologyMap_bandPairInclusion`). So the finiteness, the weak and
strong inequalities, Euler's equality and the polynomial identity hold as well for the numbers
`bᵢ = rank Hᵢ(W, f⁻¹(a); V)` of the cobordism relative to its incoming boundary.

Read from the other end, `W` is the band of `-f` between `-b` and `-a`, relative to its incoming
boundary `f⁻¹(b)` (`TauCeti.bandPair_neg`). A critical point of index `λ` of `f` has index
`dim M - λ` for `-f`. So the same statements hold for the numbers `bᵢ = rank Hᵢ(W, f⁻¹(b); V)` of
the cobordism relative to its outgoing boundary, with `cᵢ` the number of critical points of index
`dim M - i` with values in `[a, b)`. Comparing the two Euler equalities, the Euler characteristics
of `(W, f⁻¹(b))` and `(W, f⁻¹(a))` agree up to the sign `(-1)^(dim M)`.

For compact `M` all of `M` is such a band, with `M_a = ∅`, and the same statements hold for the
singular homology `Hᵢ(M; V)` and the numbers `cᵢ` of critical points of index `i` on `M`. In
particular the singular homology of a compact manifold admitting a Morse function is finitely
generated in every degree.

Over `ℤ` the ranks ignore torsion, so these are the inequalities for the ranks of integral
homology. The finiteness needs no rank--nullity: for a finitely generated module `V` over a
noetherian ring `k`, the relative homology `Hₙ(M_b, M_a; V)` is finitely generated
(`TauCeti.IsMorse.finite_singularHomology_sublevelPair`), and so is the homology of the cobordism
relative to either boundary. For compact `M`, `Hₙ(M; V)` is finitely generated over a noetherian
ring (`TauCeti.IsMorse.finite_singularHomology`); this also follows from the finite CW type of `M`
(`TauCeti.IsMorse.finiteCWType` and `TauCeti.finite_singularHomology_of_finiteCWType`).

The proof is Milnor's. Across a single critical level the sublevel pair has the relative homology
of a finite CW pair with one `i`-cell for each critical point of index `i`
(`TauCeti.IsMorse.exists_relCWComplex_isIso_singularHomologyMap_sublevelPair`), where finiteness
over a noetherian ring and the strong Morse inequalities hold for CW pairs. Across a band without
critical points the relative homology vanishes, by the deformation retraction of `M_b` onto `M_a`
(`TauCeti.isZero_singularHomology_sublevelPair_of_mfderiv_ne_zero`).
A band is cut at the critical values it contains into finitely many such pieces
(`TauCeti.IsMorse.band_induction`), and the long exact sequence of the triple
`M_a ⊆ M_m ⊆ M_b` shows that the alternating sums `Sₙ` are subadditive
(`TauCeti.TopTriple.sum_range_neg_one_pow_mul_finrank_singularHomology_totalPair_le`, in the form
`TauCeti.finite_and_sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_add`),
while the critical counts are additive. The weak inequalities follow from
`TauCeti.le_of_forall_sum_range_neg_one_pow_mul_le`, and Euler’s equality follows from
`TauCeti.sum_range_neg_one_pow_mul_eq_of_le_succ`. The polynomial identity follows from
`TauCeti.exists_sum_range_monomial_eq_add_mul`, and the lacunary principle follows from
`TauCeti.eq_of_forall_sum_range_neg_one_pow_mul_le`.

The coefficients of `Q` are ranks of boundary maps. Cut the band at regular values
`a = s 0 ≤ s 1 ≤ ⋯ ≤ s (N + 1) = b` so that each piece `f⁻¹[s j, s (j + 1)]` contains at most one
critical value; on a compact manifold such values exist, since a Morse function has finitely many
critical values (`TauCeti.exists_monotone_isCriticalBand_of_finite_image_criticalPoints`). Each
piece then has `bᵢ = cᵢ rank V`, and summing the defects of subadditivity of `Sₙ` over the triples
`(M_{s (j + 2)}, M_{s (j + 1)}, M_{s 0})` (`Monotone.sum_range_finrank_range_singularHomologyδ_eq`)
shows that the coefficient of `tⁿ` in `Q` is the sum over `j < N` of the ranks of the connecting
maps `Hₙ₊₁(M_{s (j + 2)}, M_{s (j + 1)}) ⟶ Hₙ(M_{s (j + 1)}, M_{s 0})`
(`TauCeti.IsMorse.coeff_eq_sum_range_finrank_range_singularHomologyδ_sublevelPair`).

## Main results

* `TauCeti.IsMorse.finite_singularHomology_sublevelPair`,
  `TauCeti.IsMorse.finite_singularHomology_bandPair`,
  `TauCeti.IsMorse.finite_singularHomology_upperBandPair`: finite generation of the relative
  homology of a compact band and of the cobordism relative to either boundary, with coefficients
  in a finitely generated module over a noetherian ring.
* `TauCeti.IsMorse.finrank_singularHomology_sublevelPair_le`,
  `TauCeti.IsMorse.sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le`,
  `TauCeti.IsMorse.sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_eq` and
  `sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_eq_of_manifoldMorseIndex_ne`:
  the weak and strong Morse inequalities and Euler's equality for a compact band between regular
  values (for `n ≥ dim M`, or whenever no critical point in `(a, b]` has index `n + 1`).
* `TauCeti.IsMorse.exists_sum_range_monomial_sublevelPair_eq_add_mul`,
  `TauCeti.IsMorse.sum_range_finrank_singularHomology_sublevelPair_le` and
  `TauCeti.IsMorse.finrank_singularHomology_sublevelPair_eq_of_forall_ne_add_one`: the Morse
  polynomial identity, the bound on the total Betti number and the lacunary principle for such a
  band.
* `TauCeti.IsMorse.finrank_singularHomology_bandPair_le`,
  `TauCeti.IsMorse.sum_range_neg_one_pow_mul_finrank_singularHomology_bandPair_le`,
  `TauCeti.IsMorse.sum_range_neg_one_pow_mul_finrank_singularHomology_bandPair_eq` and
  `TauCeti.IsMorse.exists_sum_range_monomial_bandPair_eq_add_mul`: the same statements for the
  cobordism `f⁻¹[a, b]` relative to its incoming boundary `f⁻¹(a)`.
* `TauCeti.IsMorse.finrank_singularHomology_upperBandPair_le`,
  `TauCeti.IsMorse.sum_range_neg_one_pow_mul_finrank_singularHomology_upperBandPair_le`,
  `TauCeti.IsMorse.sum_range_neg_one_pow_mul_finrank_singularHomology_upperBandPair_eq` and
  `TauCeti.IsMorse.exists_sum_range_monomial_upperBandPair_eq_add_mul`: the same statements for
  the cobordism relative to its outgoing boundary `f⁻¹(b)`, with critical points counted by their
  complementary index.
* `IsMorse.sum_range_neg_one_pow_mul_finrank_singularHomology_upperBandPair_eq_neg_one_pow_mul`:
  the Euler characteristics of the cobordism relative to its two boundaries agree up to the sign
  `(-1)^(dim M)`.
* `TauCeti.IsMorse.sum_range_finrank_range_singularHomologyδ_sublevelPair_eq` and
  `TauCeti.IsMorse.coeff_eq_sum_range_finrank_range_singularHomologyδ_sublevelPair`: for a band
  cut at regular values into pieces with at most one critical value each, the gap in the `n`-th
  strong inequality, which is the coefficient of `tⁿ` in `Q`, is a sum of ranks of connecting maps
  of triples of sublevels.
* `TauCeti.IsMorse.finrank_singularHomology_le`,
  `TauCeti.IsMorse.sum_range_neg_one_pow_mul_finrank_singularHomology_le`,
  `TauCeti.IsMorse.sum_range_neg_one_pow_mul_finrank_singularHomology_eq`,
  `TauCeti.IsMorse.exists_sum_range_monomial_eq_add_mul`,
  `TauCeti.IsMorse.sum_range_finrank_singularHomology_le` and
  `TauCeti.IsMorse.finrank_singularHomology_eq_of_forall_ne_add_one`: the same for a compact
  manifold, with the numbers `TauCeti.criticalCount` of critical points of each index and their
  total `TauCeti.totalCriticalCount`.
* `TauCeti.IsMorse.sum_range_finrank_range_singularHomologyδ_eq` and
  `TauCeti.IsMorse.coeff_eq_sum_range_finrank_range_singularHomologyδ`: on a compact manifold, the
  coefficients of `Q` as sums of ranks of connecting maps along a cut of the values of `f` into
  pieces with at most one critical value each, which exists by
  `TauCeti.exists_monotone_isCriticalBand_of_finite_image_criticalPoints`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 5.
* R. Bott, *Lectures on Morse theory, old and new*, Bulletin of the American Mathematical
  Society 7 (1982), 331--358, Section 1.
-/

public section

noncomputable section

open CategoryTheory Module Set Topology.RelCWComplex
open Polynomial (monomial X)
open scoped ContDiff Manifold Polynomial

universe u

namespace TauCeti

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ}

section BandCount

variable (I f) in
/-- The number of critical points of `f` of index `i` with value in `(a, b]`. -/
private abbrev bandCount (a b : ℝ) (i : ℕ) : ℕ :=
  {x ∈ criticalPoints I f ∩ f ⁻¹' Ioc a b | manifoldMorseIndex I f x = i}.ncard

/-- Critical counts are additive along `a ≤ m ≤ b`, when there are finitely many critical points
with values in `(a, b]`. -/
private theorem bandCount_add {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    (hfin : (criticalPoints I f ∩ f ⁻¹' Ioc a b).Finite) (i : ℕ) :
    bandCount I f a b i = bandCount I f a m i + bandCount I f m b i := by
  have hsub {s : Set ℝ} (hs : s ⊆ Ioc a b) :
      {x ∈ criticalPoints I f ∩ f ⁻¹' s | manifoldMorseIndex I f x = i}.Finite :=
    hfin.subset fun x hx ↦ ⟨hx.1.1, hs hx.1.2⟩
  have hdisj : Disjoint
      {x ∈ criticalPoints I f ∩ f ⁻¹' Ioc a m | manifoldMorseIndex I f x = i}
      {x ∈ criticalPoints I f ∩ f ⁻¹' Ioc m b | manifoldMorseIndex I f x = i} :=
    disjoint_left.2 fun x hx hx' ↦ (not_lt.2 hx.1.2.2) hx'.1.2.1
  rw [bandCount, bandCount, bandCount, ← ncard_union_eq hdisj (hsub (Ioc_subset_Ioc_right hmb))
    (hsub (Ioc_subset_Ioc_left ham)), ← Ioc_union_Ioc_eq_Ioc ham hmb]
  congr 1
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_union]
  tauto

/-- The count vanishes if no critical point with value in `(a, b]` has index `i`. -/
private theorem bandCount_eq_zero_of_forall {a b : ℝ} {i : ℕ}
    (h : ∀ x ∈ criticalPoints I f, f x ∈ Ioc a b → manifoldMorseIndex I f x ≠ i) :
    bandCount I f a b i = 0 := by
  have : {x ∈ criticalPoints I f ∩ f ⁻¹' Ioc a b | manifoldMorseIndex I f x = i} = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x hx ↦ h x hx.1.1 hx.1.2 hx.2
  rw [bandCount, this, ncard_empty]

/-- There is no critical point of index larger than the dimension of `M`. -/
private theorem bandCount_eq_zero {a b : ℝ} {i : ℕ} (hi : finrank ℝ E < i) :
    bandCount I f a b i = 0 :=
  bandCount_eq_zero_of_forall fun _ _ _ ↦ (manifoldMorseIndex_le_finrank.trans_lt hi).ne

/-- If `c ∈ (a, b]` is the only critical value in `[a, b]`, the critical points of index `i` on the
level `c` are counted by `bandCount I f a b i`. -/
private theorem natCard_eq_bandCount {a b c : ℝ} (hac : a < c) (hcb : c ≤ b)
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc a b → f x = c) (i : ℕ) :
    Nat.card {p : ↥(criticalPoints I f ∩ f ⁻¹' {c}) // manifoldMorseIndex I f p = i} =
      bandCount I f a b i := by
  rw [bandCount, ← Nat.card_coe_set_eq]
  refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter
    (· ∈ criticalPoints I f ∩ f ⁻¹' {c}) (manifoldMorseIndex I f · = i)).trans
    (Equiv.subtypeEquivRight fun x ↦ ?_))
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, mem_Ioc]
  constructor
  · rintro ⟨⟨hx, rfl⟩, hi⟩
    exact ⟨⟨hx, hac, hcb⟩, hi⟩
  · rintro ⟨⟨hx, h₁, h₂⟩, hi⟩
    exact ⟨⟨hx, hcrit x hx ⟨h₁.le, h₂⟩⟩, hi⟩

/-- If all values of `f` lie in `(a, b]`, the critical points with values in `(a, b]` are all
critical points. -/
private theorem ncard_eq_toNat_criticalCount {a b : ℝ} (h : ∀ x, f x ∈ Ioc a b) (i : ℕ) :
    bandCount I f a b i = (criticalCount I f i).toNat := by
  rw [bandCount, criticalCount_def, ← ncard_def]
  congr 1
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
  have := h x
  tauto

end BandCount

section MorseInequalities

variable {k : Type u} [Ring k] (V : ModuleCat.{u} k)

variable (I f) in
/-- Finiteness and the strong Morse inequalities for the sublevel pair `({f ≤ b}, {f ≤ a})` with
coefficients `V`, in every degree `n`. The weak inequalities, Euler's equality, the polynomial
identity and the lacunary principle are all numerical consequences of this predicate. -/
private def MorseInequalities (a b : ℝ) (hab : a ≤ b) : Prop :=
  ∀ n : ℕ, Module.Finite k ((sublevelPair f hab).singularHomology V n : ModuleCat k) ∧
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) *
        finrank k ((sublevelPair f hab).singularHomology V i : ModuleCat k) ≤
      finrank k V * ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) * bandCount I f a b i

/-- Euler's equality at any degree `n` with no critical point of index `n + 1` follows from the
strong Morse inequalities in degrees `n` and `n + 1`. -/
private theorem MorseInequalities.sum_range_neg_one_pow_mul_eq {a b : ℝ} {hab : a ≤ b}
    (h : MorseInequalities I f V a b hab) {n : ℕ} (hno : bandCount I f a b (n + 1) = 0) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i *
        finrank k ((sublevelPair f hab).singularHomology V i : ModuleCat k) =
      finrank k V * ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * bandCount I f a b i := by
  rw [natCast_mul_sum_mul_natCast]
  exact sum_range_neg_one_pow_mul_eq_of_le_succ
    (b := fun i ↦ finrank k ((sublevelPair f hab).singularHomology V i : ModuleCat k))
    (c := fun i ↦ bandCount I f a b i * finrank k V)
    (fun m _ ↦ (h m).2.trans_eq (natCast_mul_sum_mul_natCast _ _ _ _)) (by simp [hno])

end MorseInequalities

variable {k : Type u} [Ring k] [IsNoetherianRing k] [HasRankNullity.{u} k] (V : ModuleCat.{u} k) in
/-- **The Morse inequalities along a triple of sublevels.** If they hold for
`({f ≤ m}, {f ≤ a})` and for `({f ≤ b}, {f ≤ m})`, and only finitely many critical points have
values in `(a, b]`, they hold for `({f ≤ b}, {f ≤ a})`. -/
private theorem MorseInequalities.trans {a m b : ℝ} {ham : a ≤ m} {hmb : m ≤ b}
    (hfin : (criticalPoints I f ∩ f ⁻¹' Ioc a b).Finite) (h₁ : MorseInequalities I f V a m ham)
    (h₂ : MorseInequalities I f V m b hmb) : MorseInequalities I f V a b (ham.trans hmb) := by
  -- Count each critical point `rank V` times, and add the counts of the two bands.
  have hc {s t : ℝ} (n : ℕ) :
      (finrank k V : ℤ) * ∑ i ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n - i) * (bandCount I f s t i : ℤ) =
        ∑ i ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n - i) * (finrank k V * bandCount I f s t i : ℤ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  intro n
  refine (finite_and_sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_add V
    ham hmb (c₁ := fun i ↦ finrank k V * bandCount I f a m i)
    (c₂ := fun i ↦ finrank k V * bandCount I f m b i)
    (fun n ↦ ⟨(h₁ n).1, (h₁ n).2.trans_eq (hc n)⟩)
    (fun n ↦ ⟨(h₂ n).1, (h₂ n).2.trans_eq (hc n)⟩) n).imp_right (·.trans_eq ?_)
  rw [hc]
  simp only [bandCount_add (I := I) ham hmb hfin, Nat.cast_add, mul_add]

section Manifold

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]

section RingCoeff

variable {k : Type u} [Ring k] (V : ModuleCat.{u} k)

/-- The Morse inequalities hold trivially across a compact band without critical points. -/
private theorem morseInequalities_of_forall_notMem [Nontrivial k] (hf : IsMorse I f) {a b : ℝ}
    (hab : a ≤ b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∉ Icc a b) :
    MorseInequalities I f V a b hab := by
  have hzero (n : ℕ) := isZero_singularHomology_sublevelPair_of_mfderiv_ne_zero hf.contMDiff hab
    hcompact (fun x hax hxb hx ↦ hcrit x (mem_criticalPoints_iff_mfderiv_eq_zero.2 hx) ⟨hax, hxb⟩)
    V n
  have hfin (n : ℕ) : Module.Finite k ((sublevelPair f hab).singularHomology V n : ModuleCat k) :=
    have := ModuleCat.isZero_iff_subsingleton.1 (hzero n)
    inferInstance
  have hrank (n : ℕ) :
      finrank k ((sublevelPair f hab).singularHomology V n : ModuleCat k) = 0 :=
    have := ModuleCat.isZero_iff_subsingleton.1 (hzero n)
    finrank_zero_of_subsingleton
  have hcount (i : ℕ) : bandCount I f a b i = 0 :=
    bandCount_eq_zero_of_forall fun x hx hxab ↦ (hcrit x hx (Ioc_subset_Icc_self hxab)).elim
  intro n
  simp [hfin, hrank, hcount]

end RingCoeff

section Noetherian

/-! ### Finiteness over a noetherian ring -/

variable {k : Type u} [Ring k] [IsNoetherianRing k] (V : ModuleCat.{u} k) [Module.Finite k V]

/-- Over a noetherian ring, a pair whose homology receives an isomorphism from the homology of a
finite relative CW complex `(C, D)` has finitely generated homology. -/
private theorem finite_singularHomology_of_isIso_complexBasePair {C D : Set M}
    [Topology.RelCWComplex C D] [Topology.RelCWComplex.Finite C] {P : TopPair.{u}}
    {φ : TopPair.ofInclusion (X := TopCat.of M) (base_subset_complex (C := C)) ⟶ P} {n : ℕ}
    (hiso : IsIso (TopPair.singularHomologyMap φ V n)) :
    Module.Finite k (P.singularHomology V n : ModuleCat k) := by
  have : _root_.Finite (cell C n) := FiniteType.finite_cell n
  have h := finite_singularHomology_complexBasePair C V n
  rw [complexBasePair_eq_ofInclusion] at h
  exact Module.Finite.equiv (asIso (TopPair.singularHomologyMap φ V n)).toLinearEquiv

namespace IsMorse

section Compact

variable [CompactSpace M]

end Compact

end IsMorse

end Noetherian

variable {k : Type u} [Ring k] [IsNoetherianRing k] [HasRankNullity.{u} k] (V : ModuleCat.{u} k)
  [Module.Finite k V]

namespace IsMorse

section Sublevel

/-- **The Morse inequalities across one critical level.** If the band `f⁻¹[c - δ, c + δ]` is
compact, then for some `0 < ε ≤ δ` the Morse inequalities hold for
`({f ≤ c + ε}, {f ≤ c - ε})`. -/
private theorem exists_morseInequalities_level (hf : IsMorse I f) {c δ : ℝ} (hδ : 0 < δ)
    (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) :
    ∃ ε, ∃ hε : 0 < ε, ε ≤ δ ∧ MorseInequalities I f V (c - ε) (c + ε) (by linarith) := by
  obtain ⟨δ', hδ', hδ'δ, hsub⟩ := hf.exists_criticalPoints_inter_preimage_Icc_subset hδ hcompact
  have hcompact' : IsCompact (f ⁻¹' Icc (c - δ') (c + δ')) :=
    hcompact.of_isClosed_subset (isClosed_Icc.preimage hf.contMDiff.continuous)
      (preimage_mono (Icc_subset_Icc (by linarith) (by linarith)))
  obtain ⟨ε, hε, hεδ', C, _, _, hC, hcell, hiso⟩ :=
    hf.exists_relCWComplex_isIso_singularHomologyMap_sublevelPair hδ' hcompact'
  refine ⟨ε, hε, hεδ'.trans hδ'δ, fun n ↦ ?_⟩
  -- The cells of `C` are counted by the critical points on the level `c`, which are those with
  -- values in `(c - ε, c + ε]`.
  have hcount (i : ℕ) : Nat.card (cell C i) = bandCount I f (c - ε) (c + ε) i := by
    rw [Nat.card_congr (hcell i).some]
    exact natCard_eq_bandCount (by linarith) (by linarith)
      (fun x hx hxε ↦ hsub ⟨hx, Icc_subset_Icc (by linarith) (by linarith) hxε⟩) i
  -- The relative homology of the sublevel pair is that of the CW pair `(C, {f ≤ c - ε})`.
  have hrank (i : ℕ) : finrank k ((complexBasePair C).singularHomology V i : ModuleCat k) =
      finrank k ((sublevelPair f (a := c - ε) (b := c + ε) (by linarith)).singularHomology V i :
        ModuleCat k) := by
    rw [complexBasePair_eq_ofInclusion]
    exact (@asIso _ _ _ _ _ (hiso V i)).toLinearEquiv.finrank_eq
  refine ⟨finite_singularHomology_of_isIso_complexBasePair V (hiso V n), ?_⟩
  have h := sum_range_neg_one_pow_mul_finrank_singularHomology_complexBasePair_le C V
    (n := n) fun i _ ↦ FiniteType.finite_cell i
  simpa only [hrank, hcount] using h

/-- **The Morse inequalities across a compact band between regular values**, by induction over its
critical levels. -/
private theorem morseInequalities (hf : IsMorse I f) {a b : ℝ} (hab : a ≤ b)
    (hcompact : IsCompact (f ⁻¹' Icc a b)) (ha : IsRegularValue I 𝓘(ℝ) f a)
    (hb : IsRegularValue I 𝓘(ℝ) f b) : MorseInequalities I f V a b hab :=
  hf.band_induction hab hcompact ha hb
    (fun _ _ hst hcompact hcrit ↦ morseInequalities_of_forall_notMem V hf hst hcompact hcrit)
    (fun _ _ _ _ _ hδ hcompact ↦ hf.exists_morseInequalities_level V hδ hcompact)
    fun _ _ _ _ _ hcompact h₁ h₂ ↦ h₁.trans V
      ((hf.finite_criticalPoints_inter hcompact).subset
        (inter_subset_inter_right _ (preimage_mono Ioc_subset_Icc_self))) h₂

/-! ### Sublevel pairs -/

/-! ### The quotient polynomial as a sum of ranks -/

end Sublevel

section BandPair

/-! ### The cobordism relative to its incoming boundary -/

end BandPair

section UpperBand

/-! ### The cobordism relative to its outgoing boundary

The band of `-f` between `-b` and `-a` is the band of `f` relative to its upper level
(`TauCeti.bandPair_neg`), and the critical points of index `i` of `-f` are those of index
`dim M - i` of `f`. So the statements for the band pair of `-f` give the Morse inequalities for the
upper band pair `(f⁻¹[a, b], f⁻¹(b))`, with the critical points counted by their complementary
index. -/

end UpperBand

section Compact

/-! ### Compact manifolds -/

variable [CompactSpace M]

/-- On a compact manifold, take `a < f < b`. The Morse inequalities hold for the sublevel pair
`({f ≤ b}, {f ≤ a}) = (M, ∅)`, whose relative homology is the singular homology of `M` and whose
critical counts are those of `f`. -/
private theorem exists_morseInequalities_univ (hf : IsMorse I f) :
    ∃ a b : ℝ, ∃ hab : a ≤ b, MorseInequalities I f V a b hab ∧
      (∀ n, Nonempty (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj V).obj
        (TopCat.of M) ≅ (sublevelPair f hab).singularHomology V n)) ∧
      (∀ i, bandCount I f a b i = (criticalCount I f i).toNat) ∧ ∀ x, f x ∈ Ioc a b := by
  obtain ⟨a, b, hab, hcompact, ha, hb, hf'⟩ :=
    exists_isRegularValue_forall_mem_Ioo (I := I) hf.contMDiff.continuous
  replace hf' (x : M) : f x ∈ Ioc a b := Ioo_subset_Ioc_self (hf' x)
  refine ⟨a, b, hab, hf.morseInequalities V hab hcompact ha hb,
    fun n ↦ ⟨singularHomologyIsoSublevelPair hab (fun x ↦ (hf' x).1)
      (fun x ↦ (hf' x).2) V n⟩, ncard_eq_toNat_criticalCount hf', hf'⟩

/-- **Euler's equality.** For a Morse function `f` on a compact boundaryless manifold `M`, write
`bᵢ` for the rank of `Hᵢ(M; V)` and `cᵢ` for the number of critical points of index `i`.
Then `∑ᵢ₌₀ⁿ (-1)ⁱ bᵢ = (∑ᵢ₌₀ⁿ (-1)ⁱ cᵢ) rank V` for every `n ≥ dim M`. -/
theorem sum_range_neg_one_pow_mul_finrank_singularHomology_eq (hf : IsMorse I f)
    {n : ℕ} (hn : finrank ℝ E ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i *
        finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) i).obj V).obj
          (TopCat.of M)) =
      finrank k V * ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (criticalCount I f i).toNat := by
  obtain ⟨a, b, hab, h, he, hc, -⟩ := hf.exists_morseInequalities_univ V
  have hr (i : ℕ) := (he i).some.toLinearEquiv.finrank_eq
  simp only [hr, ← hc]
  exact h.sum_range_neg_one_pow_mul_eq V (bandCount_eq_zero (by lia))

end Compact

end IsMorse

end Manifold

end TauCeti
