/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Morse/Cell/Homology.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.MorseInequalities
public import TauCeti.Geometry.Manifold.Morse.Deformation.Homology
public import TauCeti.Geometry.Manifold.Morse.RelCWComplex
public import TauCeti.Analysis.Real.Sqrt

/-!
# Relative homology across a critical level of a Morse function

Let `f` be a Morse function and `c` a value with a compact band `f⁻¹[c - δ, c + δ]`. Milnor's
cell attachment theorem in CW form (`TauCeti.IsMorse.exists_relCWComplex_sublevel_deformation`)
gives a small `ε > 0` and a finite relative CW complex `C` over the lower sublevel
`M_{c-ε} = {f ≤ c - ε}`, with one `m`-cell for each critical point of index `m` on the level `c`,
onto which the upper sublevel `M_{c+ε}` strong deformation retracts. Since the deformation fixes
`C ⊇ M_{c-ε}`, the relative singular homology of the sublevel pair
`TauCeti.sublevelPair f : (M_{c+ε}, M_{c-ε})` is the relative homology of the CW pair
`(C, M_{c-ε})`, by the map induced by the inclusion of pairs
(`TauCeti.IsMorse.exists_relCWComplex_isIso_singularHomologyMap_sublevelPair`).

Every cell of `C` is attached directly along `M_{c-ε}`, so all cellular differentials of `C`
vanish, and the relative homology is free on the critical points
(`TauCeti.IsMorse.exists_singularHomology_sublevelPair_iso_sigma`): `Hₙ(M_{c+ε}, M_{c-ε}; R)` is
the coproduct of one copy of `R` for each critical point of index `n` on the level `c`, for
coefficients in any abelian category with coproducts. Over a ring with rank--nullity and the strong
rank condition, it has rank the number of these critical points times the rank of the finitely
generated coefficients (`TauCeti.IsMorse.exists_finrank_singularHomology_sublevelPair_eq`). This
is the ordinary Morse case of the identification of the relative homology across a critical level
with the homology of the critical set shifted by the index. In particular, if every critical point
on the level has index at most `d`, the relative homology of the sublevel pair is concentrated in
degrees at most `d`
(`TauCeti.IsMorse.exists_isZero_singularHomology_sublevelPair_of_manifoldMorseIndex_le`).

The width `ε` can be removed: if `a < c < b`, the band `f⁻¹[a, b]` is compact and `c` is its only
critical value, then the collars `f⁻¹[a, c - ε]` and `f⁻¹[c + ε, b]` carry no relative homology,
and the long exact sequences of triples identify `Hₙ(M_b, M_a)` with `Hₙ(M_{c+ε}, M_{c-ε})`
(`TauCeti.IsMorse.nonempty_singularHomology_sublevelPair_iso_sigma` and
`TauCeti.IsMorse.finrank_singularHomology_sublevelPair_eq`). These are the groups
`Hₙ(M_{aⱼ₊₁}, M_{aⱼ})` of a filtration of `M` by sublevels at values `aⱼ` separating the critical
values.

The free generators are the cells themselves. For disjoint charts `ψ i` in which
`f = c - Σ_{j < k i} yⱼ² + Σ_{j ≥ k i} yⱼ²`, whose sources contain the critical points of a compact
band `f⁻¹[c - ε, c + ε]`, the characteristic maps `w ↦ ψ i⁻¹(√ε • (w, 0))` of the cells, as maps
of pairs `(Dᵐ, ∂Dᵐ) ⟶ (M_{c+ε}, M_{c-ε})` (`OpenPartialHomeomorph.morseCharacteristicPairMap`),
induce an isomorphism `∐_{k i = m} Hₘ(Dᵐ, ∂Dᵐ; R) ≅ Hₘ(M_{c+ε}, M_{c-ε}; R)` in every degree `m`
(`TauCeti.isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap`). So the summand of a
critical point is the image of the fundamental class of its disc pair under the characteristic map
of its own chart, not merely some copy of the coefficients. For a Morse function the normalized
Morse charts at the critical points on the level provide such charts, for every small width
(`TauCeti.IsMorse.exists_isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap`).

## Main results

* `TauCeti.IsMorse.exists_relCWComplex_isIso_singularHomologyMap_sublevelPair`: across a
  critical level, the inclusion of a finite CW pair with one cell for each critical point, of
  dimension its index, induces isomorphisms on relative homology with the sublevel pair.
* `TauCeti.IsMorse.exists_singularHomology_sublevelPair_iso_sigma` and
  `TauCeti.IsMorse.exists_finrank_singularHomology_sublevelPair_eq`: the relative homology across
  a critical level is free on the critical points of the level, graded by their index.
* `TauCeti.IsMorse.exists_isZero_singularHomology_sublevelPair_of_manifoldMorseIndex_le`:
  vanishing above a bound on the indices of the critical points on the level.
* `TauCeti.IsMorse.nonempty_singularHomology_sublevelPair_iso_sigma` and
  `TauCeti.IsMorse.finrank_singularHomology_sublevelPair_eq`: the same for a compact band with a
  single critical value.
* `TauCeti.isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap` and
  `TauCeti.IsMorse.exists_isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap`: the
  characteristic maps of the cells induce an isomorphism from the coproduct of the relative
  homologies of their disc pairs onto the relative homology across the level.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.2 and Section 5.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, Theorem 2.35.
-/

public section

noncomputable section

open CategoryTheory Limits Module Set Topology Topology.RelCWComplex
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] {f : M → ℝ} {c δ : ℝ}

/-- **The relative homology across a critical level is cellular.** Let `f` be a Morse function and
`c` a value with a compact band `f⁻¹[c - δ, c + δ]`. For some `0 < ε ≤ δ` there is a finite
relative CW complex `C` over `{f ≤ c - ε}`, whose `m`-cells correspond to the critical points of
index `m` on the level `c`, such that for every coefficient object the inclusion of pairs
`(C, {f ≤ c - ε}) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` induces isomorphisms on relative singular
homology. -/
theorem IsMorse.exists_relCWComplex_isIso_singularHomologyMap_sublevelPair
    (hf : IsMorse I f) (hδ : 0 < δ) (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) :
    ∃ ε, ∃ hε : 0 < ε, ε ≤ δ ∧ ∃ (C : Set M) (_ : RelCWComplex C {x | f x ≤ c - ε})
      (_ : RelCWComplex.Finite C) (hC : C ⊆ {x | f x ≤ c + ε}),
      (∀ m, Nonempty (cell C m ≃
        {p : ↥(criticalPoints I f ∩ f ⁻¹' {c}) // manifoldMorseIndex I f p = m})) ∧
      ∀ {A : Type v} [Category.{w} A] [HasCoproducts.{u} A] [Preadditive A]
        [CategoryWithHomology A] (R : A) (n : ℕ),
        IsIso ((TopPair.ofInclusion (X := TopCat.of M) (base_subset_complex (C := C))
          ).singularHomologyMap (TopPair.ofInclusionMap (Y := TopCat.of M) _
            (sublevel_mono f (a := c - ε) (b := c + ε) (by linarith))
            (ContinuousMap.inclusion hC) fun _ hx ↦ hx) R n) := by
  obtain ⟨ε, hε, hεδ, C, _, _, hC, hcell, -, r, -, ⟨G⟩⟩ :=
    hf.exists_relCWComplex_sublevel_deformation hδ hcompact
  exact ⟨ε, hε, hεδ, C, inferInstance, inferInstance, hC, fun m ↦ ⟨(hcell m).choose⟩, fun R n ↦
    TopPair.isIso_singularHomologyMap_ofInclusionMap_inclusion_of_homotopyRel
      (X := TopCat.of M) base_subset_complex hC r G R n⟩

/-! ### Bands with a single critical value -/

/-! ### The characteristic maps of the cells -/

section CharacteristicMap

open Function Metric

variable {ι : Type u} [Finite ι] {n : ℕ} {ε : ℝ}

end CharacteristicMap

end TauCeti
