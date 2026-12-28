/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Morse/Deformation/Homology.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.Triple
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.Deformation
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Band

/-!
# Relative homology of bands: without critical points, and above a regular level

Let `f` be a smooth real function on a boundaryless finite-dimensional manifold `M`, and let
`a ≤ b` be such that the band `f⁻¹[a, b]` is compact and contains no critical point of `f`. The
sublevel `{f ≤ a}` is a strong deformation retract of `{f ≤ b}`
(`TauCeti.exists_sublevelDeformation`), so the relative singular homology of the sublevel pair
`({f ≤ b}, {f ≤ a})` vanishes in every degree, for coefficients in any preadditive category with
coproducts and homology (`TauCeti.isZero_singularHomology_sublevelPair_of_mfderiv_ne_zero`), and
the inclusion `{f ≤ a} ⊆ {f ≤ b}` induces isomorphisms on singular homology
(`TauCeti.isIso_homologyMap_map_sublevelPair_of_mfderiv_ne_zero`).

The band `f⁻¹[a, b]` itself, relative to its lower level `f⁻¹(a)`, has the same relative homology
as the sublevel pair, whatever the critical points inside the band, as soon as `a` is a regular
value and the band is compact: the inclusion of pairs `(f⁻¹[a, b], f⁻¹(a)) ⟶ ({f ≤ b}, {f ≤ a})`
induces isomorphisms (`TauCeti.isIso_singularHomologyMap_bandPairInclusion`). When `b` is regular
as well, the band is a compact cobordism between the levels `f⁻¹(a)` and `f⁻¹(b)`, so statements
about sublevel pairs, such as the Morse inequalities, apply to the cobordism relative to its
incoming boundary. The proof uses a collar `f⁻¹[a, a']` without critical points above the
regular level: the flow lowering `f` at unit speed through it retracts the collar onto `f⁻¹(a)`
and `{f ≤ a'}` onto `{f ≤ a}`, so both subspaces may be enlarged by the collar, and then excision
of `{f < a}` from `({f ≤ b}, {f ≤ a'})` leaves `(f⁻¹[a, b], f⁻¹[a, a'])`.

Consequently, regular collars can be cut off a band. If `a ≤ s ≤ t ≤ b` and the bands
`f⁻¹[a, s]` and `f⁻¹[t, b]` are compact and free of critical points, the long exact sequences of
the triples `{f ≤ a} ⊆ {f ≤ t} ⊆ {f ≤ b}` and `{f ≤ a} ⊆ {f ≤ s} ⊆ {f ≤ t}` identify the relative
homology of `({f ≤ b}, {f ≤ a})` with that of `({f ≤ t}, {f ≤ s})`, for coefficients in an
abelian category with coproducts (`TauCeti.singularHomologySublevelPairIsoOfCollars`). Both
identifications are induced by inclusions of pairs
(`TauCeti.singularHomologyMap_innerToTotal_comp_singularHomologySublevelPairIsoOfCollars_hom`), and
the resulting isomorphism is compatible with the inclusion of any pair `(K, L)` with `K ⊆ {f ≤ t}`
and `L ⊆ {f ≤ a}` (`TauCeti.singularHomologyMap_comp_singularHomologySublevelPairIsoOfCollars_hom`)
and with the inclusions into `({f ≤ b}, {f ≤ s})`
(`singularHomologySublevelPairIsoOfCollars_hom_comp_singularHomologyMap_sublevelPairInclusion`).
Enlarging `({f ≤ t}, {f ≤ s})` to `({f ≤ b}, {f ≤ s})` across a regular collar `f⁻¹[t, b]` is
itself an isomorphism on homology
(`TauCeti.isIso_singularHomologyMap_sublevelPairInclusion_of_mfderiv_ne_zero`).

In particular the relative homology of a band around an isolated critical value `c` depends only on
`c`: if `c` is the only critical value of `f` in the compact bands `f⁻¹[s, t]` and `f⁻¹[s', t']`,
with `s, s' < c < t, t'`, then `Hₙ({f ≤ t}, {f ≤ s})` and `Hₙ({f ≤ t'}, {f ≤ s'})` are both
identified with `Hₙ({f ≤ min t t'}, {f ≤ max s s'})`
(`TauCeti.singularHomologySublevelPairIsoOfCriticalValue`), compatibly with the maps induced by
the inclusions of `({f ≤ min t t'}, {f ≤ min s s'})` into both pairs
(`TauCeti.singularHomologyMap_comp_singularHomologySublevelPairIsoOfCriticalValue_hom`). These
identifications are natural in continuous maps `g : M → M'` which do not raise values,
`f' ∘ g ≤ f`, such as a diffeomorphism with `f = f' ∘ g`: they commute with the maps induced by `g`
on the sublevel pairs (`TauCeti.singularHomologySublevelPairIsoOfCollars_hom_naturality`,
`TauCeti.singularHomologySublevelPairIsoOfCriticalValue_hom_naturality` and
`TauCeti.singularHomologySublevelPairIsoSymmetricBand_hom_naturality`). This is
the contribution of the critical level `c` to the Morse inequalities of a filtration of `M` by
sublevels cut between the critical values
(`TauCeti.sum_range_neg_one_pow_mul_finrank_singularHomology_le_sum_sublevelPair`), whatever the
cut.

## Main results

* `TauCeti.isZero_singularHomology_sublevelPair_of_mfderiv_ne_zero`: a compact band without
  critical points carries no relative homology.
* `TauCeti.isIso_homologyMap_map_sublevelPair_of_mfderiv_ne_zero`: so the inclusion of the lower
  sublevel into the upper one induces isomorphisms on homology.
* `TauCeti.isIso_singularHomologyMap_bandPairInclusion`: above a regular value, a compact band
  relative to its lower level has the relative homology of the sublevel pair.
* `TauCeti.singularHomologySublevelPairIsoOfCollars`: regular collars can be cut off a band
  without changing the relative homology of the sublevel pair.
* `TauCeti.singularHomologySublevelPairIsoOfCriticalValue`: the relative homology of a compact
  band around an isolated critical value does not depend on the band; the identification is
  induced by inclusions of pairs
  (`TauCeti.singularHomologyMap_comp_singularHomologySublevelPairIsoOfCriticalValue_hom`).
* `TauCeti.isIso_singularHomologyMap_sublevelPairInclusion_of_mfderiv_ne_zero`: enlarging
  a sublevel pair across a regular collar at the top is an isomorphism on homology.
* `TauCeti.isIso_singularHomologyMap_ofInclusionMap_sublevelPair_iff`: an inclusion of pairs
  `(K, L) ⟶ ({f ≤ b}, {f ≤ a})` is an isomorphism on relative homology exactly when it is one
  after cutting off regular collars of the band.
* `TauCeti.singularHomologySublevelPairIsoSymmetricBand`: in particular a compact band around an
  isolated critical value `c` can be narrowed to any `f⁻¹[c - ε, c + ε]` inside it.
* `TauCeti.singularHomologySublevelPairIsoSymmetricBand_hom_naturality`: narrowing a band is
  natural in maps `g` with `f' ∘ g ≤ f`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.1.
* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, §3.
-/

public section

noncomputable section

open CategoryTheory Limits Set
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] {f : M → ℝ} {a b : ℝ}
  {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]

/-- **A band without critical points carries no relative homology.** If the band `f⁻¹[a, b]` is
compact and contains no critical point of the smooth function `f`, the relative singular homology
of the sublevel pair `({f ≤ b}, {f ≤ a})` vanishes in every degree. -/
theorem isZero_singularHomology_sublevelPair_of_mfderiv_ne_zero (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hab : a ≤ b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hreg : ∀ x, a ≤ f x → f x ≤ b → mfderiv I 𝓘(ℝ) f x ≠ 0) (R : C) (n : ℕ) :
    IsZero ((sublevelPair f hab).singularHomology R n) := by
  obtain ⟨r, -, ⟨G⟩⟩ := exists_sublevelDeformation hf hab hcompact hreg
  have e : sublevelInclusion f a b hab = .inclusion (sublevel_mono f hab) := by ext; simp
  rw [e] at G
  exact TopPair.isZero_singularHomology_ofInclusion_of_homotopyRel (X := TopCat.of M)
    (sublevel_mono f hab) r G R n

variable {A : Type v} [Category.{w} A] [HasCoproducts.{u} A] [Abelian A]

/-! ### Naturality in maps which do not raise values -/

section Naturality

variable {E' H' : Type*} {M' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ M'] [T2Space M'] {f' : M' → ℝ}
  (g : C(M, M')) (hg : ∀ x, f' (g x) ≤ f x)

end Naturality

end TauCeti
