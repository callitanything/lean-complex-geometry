/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Measure/Restrict.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Sets.Opens

/-!
# Restricted measures

A restricted pushforward is a scalar multiple of a measure exactly when the corresponding
factorization of preimage-event probabilities holds (`TauCeti.map_restrict_eq_smul_iff`). This
converts restricted distribution identities into independence identities and back without
requiring the restricting event to be measurable.

Restricting a measure to the whole space, written as the top open set, does not change it
(`MeasureTheory.Measure.restrict_coe_opens_top`), and neither does its almost-everywhere filter
(`MeasureTheory.Measure.ae_restrict_coe_opens_top`), so almost-everywhere statements for the
measure hold for the restriction (`MeasureTheory.Measure.ae_le_ae_restrict_coe_opens_top`).
Spaces of functions on an open set `Ω` are built on `μ.restrict Ω`, so this identifies their
whole-space instances with the spaces for `μ`.

On a linearly ordered space with the order topology, a property of almost every point of
`(a, b)` holds at almost every point close to `a` on the right: the filter `𝓝[>] a ⊓ ae μ` of
essential right limits refines `ae (μ.restrict (Ioo a b))`
(`TauCeti.nhdsGT_inf_ae_le_ae_restrict_Ioo`).

On a finite type, the restriction of a measure to its points of finite mass is a finite measure
(`MeasureTheory.Measure.isFiniteMeasure_restrict_setOf_measure_singleton_ne_top`).

Two functions agree almost everywhere on a null-measurable set `s` exactly when their indicators
of `s` agree almost everywhere (`MeasureTheory.ae_eq_restrict_iff_indicator_ae_eq₀`, the
null-measurable form of Mathlib's `MeasureTheory.ae_eq_restrict_iff_indicator_ae_eq`).

Splitting a restriction along a second set `E` bounds it by the restriction to `s ∩ E` plus the
mass of `Eᶜ` under the restriction to `s`, with no measurability assumption
(`MeasureTheory.Measure.restrict_apply_le_restrict_inter_add_compl`); this is the counting step of
the comparison between conditioning on `s` and on `s ∩ E`.

Restricting `μ.restrict (s ∩ u)` further to a measurable set `t`, or evaluating it on `t`, folds `t`
into the first factor as `(s ∩ t) ∩ u` (`MeasureTheory.Measure.restrict_inter_restrict`,
`MeasureTheory.Measure.restrict_inter_apply`).

Summing the measures of the cells `S ∩ a ⁻¹' {i}` of a set `S` cut out by a measurable label
`a` into a countable type gives the measure of `S`
(`MeasureTheory.tsum_measure_inter_preimage_singleton`); for `S = univ`, summing the measures of
the atoms `a ⁻¹' {i}` gives the total mass
(`MeasureTheory.tsum_measure_preimage_singleton_eq_measure_univ`), and for the identity label the
masses of the points of a countable space sum to the total mass
(`MeasureTheory.Measure.tsum_apply_singleton`).

Restricting the completion of a measure to any set gives the same value on every set as
restricting the measure itself (`MeasureTheory.Measure.completion_restrict_apply`); no set needs to
be null measurable.

For a map `f` into a Lindelöf space, a measure is determined by its restrictions to the preimages
of the sets of an open cover (`MeasureTheory.Measure.ext_of_restrict_preimage`).

Splitting a closed box `Set.Icc a b` in a product `∀ i, α i` along a total coordinate `k` at
`t ∈ Set.Icc (a k) (b k)` splits the restricted measure `μ.restrict (Set.Icc a b)` whenever the
two sub-boxes are almost-everywhere disjoint
(`MeasureTheory.Measure.restrict_Icc_update_add_restrict_Icc_update`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

/-- Restricting a measure to the whole space, as the top open set, does not change it. -/
theorem restrict_coe_opens_top {α : Type*} {_ : MeasurableSpace α} [TopologicalSpace α]
    (μ : Measure α) :
    μ.restrict ((⊤ : TopologicalSpace.Opens α) : Set α) = μ := by
  rw [TopologicalSpace.Opens.coe_top, restrict_univ]

end MeasureTheory.Measure

namespace TauCeti

end TauCeti

namespace MeasureTheory

end MeasureTheory

namespace MeasureTheory.Measure

end MeasureTheory.Measure
