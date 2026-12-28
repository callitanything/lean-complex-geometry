/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Homology/Split.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import TauCeti.Algebra.Homology.Boundaries
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Split complexes are homotopy equivalent to complexes with zero differential

Let `K` be a homological complex, of any shape, in an abelian category.  Write `Zᵢ` for its cycles
and `Hᵢ` for its homology.  Suppose that in every degree the inclusion `Zᵢ ⟶ Kᵢ` of the cycles is
a split monomorphism and the projection `Zᵢ ⟶ Hᵢ` onto the homology is a split epimorphism.  Then
`K` is chain homotopy equivalent to the complex with terms `Hᵢ` and zero differentials
(`HomologicalComplex.exists_homotopyEquiv_d_eq_zero`).

Both hypotheses hold for every complex of vector spaces, and more generally of semisimple modules
(see `TauCeti.Algebra.Homology.Semisimple`).  The second holds whenever the homology objects are
projective (`HomologicalComplex.isSplitEpi_homologyπ_of_projective`).  The first holds for a
complex of projective modules over a principal ideal domain, since the image of the differential
out of `Kᵢ` is then projective (`HomologicalComplex.isSplitMono_iCycles_of_isPrincipalIdealRing`);
mathematically, the same argument works over any hereditary ring.  The result therefore reduces
statements about the homology of such complexes, such as the Künneth theorem, to complexes with
zero differential.

It also shows that a quasi-isomorphism `f : K ⟶ L` between two complexes satisfying both
hypotheses is a homotopy equivalence with underlying morphism `f` (`HomotopyEquiv.ofQuasiIso`).
Both complexes are homotopy equivalent to their complexes of homology objects, `f` induces a
quasi-isomorphism between these, and a quasi-isomorphism between complexes with zero differentials
is an isomorphism (`HomologicalComplex.isIso_of_quasiIso_of_d_eq_zero`).  So for complexes of
vector spaces, for instance real singular chains and their subcomplexes, quasi-isomorphisms and
homotopy equivalences are the same morphisms
(`HomologicalComplex.quasiIso_iff_homotopyEquivalences`).

For a chain complex indexed by `ℕ` whose terms and homology objects are projective, both
hypotheses hold over any ring.  The projection of the cycles `Zₙ` onto the projective homology
splits, so the boundaries `Bₙ = ker (Zₙ ⟶ Hₙ)` are a retract of `Zₙ`; and `Kₙ₊₁ ⟶ Bₙ` is the
cokernel of `Zₙ₊₁ ⟶ Kₙ₊₁`, so `Zₙ₊₁` splits off `Kₙ₊₁` once `Bₙ` is projective.  Starting from
`Z₀ = K₀`, induction on `n` shows that every `Zₙ` is projective and splits off
(`ChainComplex.isSplitMono_iCycles_of_projective_homology`).  This is what makes the Künneth and
universal coefficient theorems collapse over an arbitrary commutative ring for singular chains with
projective homology.  The induction up to degree `n` only uses projectivity of the homology below
`n` (`ChainComplex.isSplitMono_iCycles_of_projective_homology_lt`), so it applies for instance to a
complex which is exact below `n`.

When only the cycles split off, the projection `r ≫ π` onto the complex `K.homologyComplex` of
homology objects (`HomologicalComplex.toHomologyComplex`) is still a chain map inducing
isomorphisms on homology (`HomologicalComplex.isIso_homologyMap_toHomologyComplex`), although it
need not be a homotopy equivalence.  This is the situation for complexes of free abelian groups,
and it is what splits the Künneth short exact sequence.  This part only needs a category with zero
morphisms and homology for `K`, rather than an abelian category.

The construction is the classical splitting.  Choose a retraction `r : Kᵢ ⟶ Zᵢ` of the inclusion
`ι : Zᵢ ⟶ Kᵢ` and a section `s : Hᵢ ⟶ Zᵢ` of the projection `π : Zᵢ ⟶ Hᵢ`.  The chain maps are
`s ≫ ι : Hᵢ ⟶ Kᵢ` and `r ≫ π : Kᵢ ⟶ Hᵢ`, and their composite on `H` is the identity.  For a
relation `j → i` of the shape, the differential `Kⱼ ⟶ Kᵢ` corestricts to an epimorphism onto the
boundaries `Bᵢ = ker π` with kernel `Zⱼ`, so it is the cokernel of `Zⱼ ⟶ Kⱼ`.  The idempotent
`𝟙 - r ≫ ι` of `Kⱼ` kills `Zⱼ` and therefore factors through `Bᵢ`; the resulting map `Bᵢ ⟶ Kⱼ`
inverts the differential on the complement of the cycles.  Precomposing it with the
`Bᵢ`-component `r ≫ (𝟙 - π ≫ s)` of `Kᵢ` gives the homotopy `h : Kᵢ ⟶ Kⱼ`, with
`𝟙 - (r ≫ π) ≫ (s ≫ ι) = d h + h d`.

## Main results

* `HomologicalComplex.exists_homotopyEquiv_d_eq_zero`: a complex whose cycles split off and whose
  homology splits off its cycles is homotopy equivalent to a complex with zero differentials.
* `HomologicalComplex.isSplitEpi_homologyπ_of_projective`: the projection onto a projective
  homology object splits.
* `HomologicalComplex.isSplitMono_iCycles_of_projective`: the cycles split off a term whose
  quotient by them is projective.
* `HomologicalComplex.projective_kernel_homologyπ` and
  `HomologicalComplex.isSplitMono_iCycles_of_projective_kernel_homologyπ`: the boundaries are
  projective when the cycles and the homology are, and the cycles `Zᵢ` split off `Kᵢ` when the
  boundaries `Bⱼ` of the next degree are projective.
* `HomologicalComplex.Acyclic.isSplitMono_iCycles` and
  `HomologicalComplex.Acyclic.nonempty_homotopy_id_zero_of_projective_cycles`: in an acyclic
  complex the cycles split off once those of the next degree are projective, and an acyclic
  complex whose cycles are projective is contractible.
* `ChainComplex.projective_cycles_of_projective_homology_lt` and
  `ChainComplex.isSplitMono_iCycles_of_projective_homology_lt`: for a chain complex indexed by `ℕ`
  with projective terms whose homology is projective below degree `n`, the cycles in degree `n`
  are projective and split off; `ChainComplex.projective_cycles_of_projective_homology` and
  `ChainComplex.isSplitMono_iCycles_of_projective_homology` are the case of projective homology in
  every degree.
* `HomotopyEquiv.ofQuasiIso`: a quasi-isomorphism between two such complexes is a homotopy
  equivalence.
* `HomologicalComplex.quasiIso_iff_homotopyEquivalences`: between two such complexes, the
  quasi-isomorphisms are exactly the homotopy equivalences.
* `HomologicalComplex.homologyComplex`, `HomologicalComplex.toHomologyComplex` and
  `HomologicalComplex.isIso_homologyMap_toHomologyComplex`: the complex of homology objects, and
  the projection onto it when the cycles split off, a quasi-isomorphism.

## References

* C. Weibel, *An Introduction to Homological Algebra*, Section 1.4 (split complexes).
-/

public section

noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C : Type*} [Category* C] {ι : Type*} {c : ComplexShape ι}

section HasZeroMorphisms

variable [HasZeroMorphisms C] (K : HomologicalComplex C c)

/-- The projection from the cycles onto a projective homology object is a split epimorphism.
This only requires homology in degree `i`, in a category with zero morphisms. -/
instance isSplitEpi_homologyπ_of_projective (i : ι) [K.HasHomology i]
    [Projective (K.homology i)] : IsSplitEpi (K.homologyπ i) :=
  ⟨⟨Projective.factorThru (𝟙 _) (K.homologyπ i), Projective.factorThru_comp _ _⟩⟩

/-- The cycles of a projective term are projective when they split off the term. -/
lemma projective_cycles_of_isSplitMono (i : ι) [K.HasHomology i] [Projective (K.X i)]
    [IsSplitMono (K.iCycles i)] : Projective (K.cycles i) :=
  Retract.projective ⟨K.iCycles i, retraction _, IsSplitMono.id _⟩

/-! ### The complex of homology objects -/

variable [∀ i, K.HasHomology i]

variable [∀ i, IsSplitMono (K.iCycles i)]

namespace Split

/-! ### The inclusion of the homology objects -/

variable [∀ i, IsSplitEpi (K.homologyπ i)]

end Split

end HasZeroMorphisms

/-- The inclusion of the cycles is a split monomorphism when the quotient of the term by its cycles
is projective. This only requires homology in degree `i` and the displayed cokernel in a
preadditive category. -/
instance isSplitMono_iCycles_of_projective [Preadditive C]
    (K : HomologicalComplex C c) (i : ι) [K.HasHomology i] [HasCokernel (K.iCycles i)]
    [Projective (cokernel (K.iCycles i))] : IsSplitMono (K.iCycles i) := by
  let π := cokernel.π (K.iCycles i)
  let s := Projective.factorThru (𝟙 _) π
  have hs : s ≫ π = 𝟙 _ := Projective.factorThru_comp _ _
  let δ := cokernel.desc (K.iCycles i) (K.d i (c.next i)) (K.iCycles_d _ _)
  have hδ : π ≫ δ = K.d i (c.next i) := cokernel.π_desc _ _ _
  -- The complementary projection lands in the kernel of the outgoing differential.
  let r := K.liftCycles (𝟙 _ - π ≫ s) (c.next i) rfl (by
    simp [Preadditive.sub_comp, ← hδ, Category.assoc, reassoc_of% hs])
  refine .mk' ⟨r, ?_⟩
  rw [← cancel_mono (K.iCycles i), Category.assoc, K.liftCycles_i]
  simp [Preadditive.comp_sub, π]

/-- The boundaries `Bᵢ = ker (Zᵢ ⟶ Hᵢ)` are projective when the cycles `Zᵢ` and the homology `Hᵢ`
are: the projection of the cycles onto projective homology splits, so the boundaries are a retract
of the cycles. This only requires homology in degree `i` and the displayed kernel in a
preadditive category. -/
lemma projective_kernel_homologyπ [Preadditive C] (K : HomologicalComplex C c) (i : ι)
    [K.HasHomology i] [HasKernel (K.homologyπ i)] [Projective (K.cycles i)]
    [Projective (K.homology i)] : Projective (kernel (K.homologyπ i)) :=
  let b := binaryBiconeOfIsSplitEpiOfKernel (kernelIsKernel (K.homologyπ i))
  Retract.projective (Y := K.cycles i) ⟨b.inl, b.fst, b.inl_fst⟩

section Abelian

variable [Abelian C] (K : HomologicalComplex C c)

/-- The differential embeds the quotient of a term by its cycles into the next term. -/
instance mono_cokernelDesc_iCycles (i : ι) :
    Mono (cokernel.desc (K.iCycles i) (K.d i (c.next i)) (K.iCycles_d _ _)) :=
  (ShortComplex.exact_of_f_is_kernel
    (ShortComplex.mk (K.iCycles i) (K.d i (c.next i)) (K.iCycles_d _ _))
    (K.cyclesIsKernel i (c.next i) rfl)).mono_cokernelDesc

/-- For a relation `i → j` of the shape, the inclusion of the cycles `Zᵢ ⟶ Kᵢ` is a split
monomorphism when the boundaries `Bⱼ = ker (Zⱼ ⟶ Hⱼ)` are projective, since the differential
corestricts to a cokernel `Kᵢ ⟶ Bⱼ` of that inclusion. -/
lemma isSplitMono_iCycles_of_projective_kernel_homologyπ {i j : ι} (hij : c.Rel i j)
    [Projective (kernel (K.homologyπ j))] : IsSplitMono (K.iCycles i) :=
  have := K.epi_toBoundaries hij
  -- `0 ⟶ Zᵢ ⟶ Kᵢ ⟶ Bⱼ ⟶ 0` is short exact with projective quotient, hence split
  have hS : (ShortComplex.mk _ _ (K.iCycles_toBoundaries i j)).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (K.toBoundariesIsCokernel hij) }
  .mk' ⟨hS.splittingOfProjective.r, hS.splittingOfProjective.f_r⟩

variable [∀ i, IsSplitMono (K.iCycles i)]

namespace Split

/-! ### Inverting the differential on the complement of the cycles -/

/-! ### The homotopy -/

variable [∀ i, IsSplitEpi (K.homologyπ i)]

end Split

variable [∀ i, IsSplitEpi (K.homologyπ i)]

end Abelian

namespace Acyclic

variable [Abelian C] {K : HomologicalComplex C c} (hK : K.Acyclic)
include hK

end Acyclic

end HomologicalComplex

namespace ChainComplex

/-! ### Chain complexes of projective objects with projective homology -/

variable {C : Type*} [Category* C] [Abelian C] (K : ChainComplex C ℕ) [∀ n, Projective (K.X n)]

/-- In a chain complex indexed by `ℕ` with projective terms, the cycles in degree `n` are
projective when the homology objects below degree `n` are projective. -/
theorem projective_cycles_of_projective_homology_lt (n : ℕ)
    (h : ∀ j < n, Projective (K.homology j)) : Projective (K.cycles n) := by
  induction n with
  | zero =>
    -- no differential leaves degree `0`, so all of `K₀` is cycles
    exact Projective.of_iso K.cycles₀Iso.symm inferInstance
  | succ n ih =>
    -- by the induction hypothesis `ih`, the boundaries `Bₙ` are a retract of the projective `Zₙ`,
    -- so `0 ⟶ Zₙ₊₁ ⟶ Kₙ₊₁ ⟶ Bₙ ⟶ 0` splits and `Zₙ₊₁` is a retract of `Kₙ₊₁`
    have := ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have := h n (Nat.lt_succ_self n)
    have := K.projective_kernel_homologyπ n
    have := K.isSplitMono_iCycles_of_projective_kernel_homologyπ (i := n + 1) (j := n) rfl
    exact K.projective_cycles_of_isSplitMono (n + 1)

/-- In a chain complex indexed by `ℕ` with projective terms, the cycles in degree `n` split off
the term when the homology objects below degree `n` are projective. -/
theorem isSplitMono_iCycles_of_projective_homology_lt (n : ℕ)
    (h : ∀ j < n, Projective (K.homology j)) : IsSplitMono (K.iCycles n) := by
  cases n with
  | zero => exact IsSplitMono.of_iso _
  | succ n =>
    have := K.projective_cycles_of_projective_homology_lt n fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have := h n (Nat.lt_succ_self n)
    have := K.projective_kernel_homologyπ n
    exact K.isSplitMono_iCycles_of_projective_kernel_homologyπ (j := n) rfl

variable [∀ n, Projective (K.homology n)]

end ChainComplex

namespace HomologicalComplex

/-! ### Quasi-isomorphisms of split complexes -/

section QuasiIso

open Split

variable {C : Type*} [Category* C] [Abelian C] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex C c} [∀ i, IsSplitMono (K.iCycles i)]
  [∀ i, IsSplitEpi (K.homologyπ i)] [∀ i, IsSplitMono (L.iCycles i)]
  [∀ i, IsSplitEpi (L.homologyπ i)] (f : K ⟶ L)

end QuasiIso

end HomologicalComplex
