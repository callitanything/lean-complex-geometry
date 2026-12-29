/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Measure/Subtype.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import TauCeti.MeasureTheory.Measure.Comap

/-!
# Pullbacks of measures to subtypes

For a subset `s : Set α` (or any predicate `p : α → Prop`), the pullback
`μ.comap ((↑) : s → α)` views the ambient measure `μ` as a measure on the subtype `s` itself rather
than on `α` via `μ.restrict s`. Working on the subtype `s` is essential when `s` carries structure
of its own — for instance when `s` is an open subgroup `H` of a topological group `G`, so that `H`
is a topological group in its own right and `μ.comap (↑)` is a Haar measure on `H`.

This file records the basic functoriality, finiteness, σ-finiteness, and inner-regularity properties
of `μ.comap (↑)`:

* For any measurable map `f`, `(μ.comap f) (f ⁻¹' v) ≤ μ v` with no measurability assumption on `v`
  or injectivity assumption on `f` (`MeasureTheory.Measure.comap_preimage_le`).
* For `s ⊆ t` with `t` measurable, pulling back from `α` to `t` and then along
  `Set.inclusion hst` to `s` recovers the direct pullback to `s`.
* Pulling `μ` back to a measurable subtype of `μ`-mass `1` yields a probability measure
  (`MeasureTheory.Measure.isProbabilityMeasure_comap_subtype`).
* For a measurable set `s` and a map `f` almost everywhere measurable on `s`, pushing
  `μ.comap ((↑) : s → α)` forward along `s.domRestrict f` agrees with pushing `μ.restrict s`
  forward along `f`.
* Local finiteness and finiteness on compact sets pass from `μ` to `μ.comap (Subtype.val)` for
  every subtype `Subtype p`, with no measurability or separation assumptions; in particular, if `s`
  is σ-compact and `μ` is finite on compacts, `μ.comap ((↑) : s → α)` is σ-finite
  (`IsSigmaCompact.sigmaFinite_comap`).
* Inner regularity for compact sets on sets of finite measure (`InnerRegularCompactLTTop`) passes
  from `μ` to `μ.comap ((↑) : s → α)` for every measurable set `s`.
* `μ.comap ((↑) : s → α)` is finite when `μ s` is, so a locally finite measure pulls back to a
  finite measure on every bounded interval, and a measure charging every nonempty open set pulls
  back to one on every open interval, on every measurable set in the closure of its interior,
  and so on every nondegenerate closed interval of a densely ordered space.
* For a measurable set `s`, `Prod.map id (↑)` carries `μ.prod (ν.comap (↑))` on `α × s` to the
  restriction of `μ.prod ν` to `univ ×ˢ s`.
* Two functions agreeing off a measurable set `s` agree almost everywhere exactly when their
  restrictions to `s` agree almost everywhere for `μ.comap (↑)`.
* On a measurable conull set `s`, `μ.comap (↑)` gives each preimage `(↑) ⁻¹' B` the mass `μ B`, so
  a map between measurable conull sets preserving the pulled-back measures extends to a
  measure-preserving map of the whole spaces.
* A map between subtypes preserves the pulled-back measures when the ambient map it lifts carries
  the pushforward of one to the pushforward of the other.

## Main declarations

* `MeasurableSet.measurableEmbedding_inclusion`: `Set.inclusion hst : s → t` is a measurable
  embedding when `s` is measurable in `α`.
* `MeasureTheory.Measure.comap_preimage_le`: `(μ.comap f) (f ⁻¹' v) ≤ μ v` for measurable `f`.
* `MeasureTheory.Measure.comap_inclusion_comap_subtype_coe`: compatibility of `Measure.comap` along
  nested subtypes `s ⊆ t` with `t` measurable.
* `MeasureTheory.Measure.isProbabilityMeasure_comap_subtype`: pulling `μ` back to a measurable
  subtype of `μ`-mass `1` yields a probability measure.
* `MeasureTheory.Measure.isFiniteMeasure_comap_subtype_coe`: finiteness of `μ.comap ((↑) : s → α)`
  when `μ s < ∞`.
* `MeasureTheory.Measure.map_comap_subtype_coe_eq_self` and
  `MeasureTheory.Measure.map_subtype_coe_compl_eq_zero`: pushing and pulling measures
  concentrated on a measurable subtype `s`.
* `MeasureTheory.Measure.map_domRestrict_comap_subtypeVal`: pushing the pullback to a measurable
  subtype `s` forward along `s.domRestrict f` is pushing `μ.restrict s` forward along `f`.
* `MeasureTheory.Measure.instIsLocallyFiniteMeasureComapSubtype`,
  `MeasureTheory.Measure.instIsFiniteMeasureOnCompactsComapSubtype`: local finiteness and finiteness
  on compact sets for `μ.comap (Subtype.val)`.
* `IsSigmaCompact.sigmaFinite_comap`: σ-finiteness of `μ.comap ((↑) : s → α)` on σ-compact `s`.
* `MeasureTheory.Measure.InnerRegularCompactLTTop.comap_subtype_coe`: compact inner regularity on
  finite-measure sets for `μ.comap ((↑) : s → α)` when `s` is measurable.
* `MeasureTheory.Measure.instIsFiniteMeasureComapSubtypeIoo`, `...Ico`, `...Ioc`: finiteness of the
  pullback of a locally finite measure to a bounded interval (the closed case `[a, b]` follows from
  compactness and `instIsFiniteMeasureOnCompactsComapSubtype`).
* `MeasureTheory.Measure.instIsOpenPosMeasureComapSubtypeIoo`: the pullback to an open interval of
  a measure charging every nonempty open set charges every nonempty open set.
* `MeasureTheory.Measure.isOpenPosMeasure_comap_subtype_of_subset_closure_interior`: the same for
  a measurable set that lies in the closure of its interior, and
  `MeasureTheory.Measure.isOpenPosMeasure_comap_subtype_Icc` for a closed interval `[a, b]` with
  `a < b` in a densely ordered space.
* `MeasureTheory.measurePreserving_prodMap_subtype_coe`: the inclusion `α × s → α × β` is
  measure preserving from `μ.prod (ν.comap (↑))` to `(μ.prod ν).restrict (univ ×ˢ s)`.
* `MeasureTheory.MeasurePreserving.of_comp_eq_comp`: a map `g` with `ι' ∘ g = F ∘ ι`, for a
  measurable `ι` and a measurable embedding `ι'` such as a subtype inclusion, carries `μ` to `ν`
  when `F` carries `μ.map ι` to `ν.map ι'`.
* `MeasureTheory.ae_eq_iff_comap_subtypeVal_of_eqOn_compl`: functions agreeing off a measurable set
  `s` agree almost everywhere exactly when their restrictions to the subtype `s` do.
* `MeasureTheory.comap_subtypeVal_preimage_of_conull`: on a measurable conull set `s`,
  `μ.comap (↑) ((↑) ⁻¹' B) = μ B`.
* `MeasureTheory.MeasurePreserving.extend_subtypeVal`: extending a map between measurable conull
  sets that preserves the pulled-back measures gives a measure-preserving map of the whole spaces.
* `MeasureTheory.lintegral_map_of_measurableEmbedding_domRestrict`: pushforward integral along a map
  that is a measurable embedding on a full-measure carrier, for any nonnegative integrand without
  measurability assumptions.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace MeasureTheory.Measure

section Measurable

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Pushing the pullback of `μ` to a measurable subtype `s` forward along the restriction of `f`
to `s` agrees with pushing `μ` restricted to `s` forward along `f`. -/
theorem map_domRestrict_comap_subtypeVal (μ : Measure α) {s : Set α} (hs : MeasurableSet s)
    {f : α → β} (hf : AEMeasurable f (μ.restrict s)) :
    (μ.comap ((↑) : s → α)).map (s.domRestrict f) = (μ.restrict s).map f := by
  rw [Set.domRestrict_eq, ← AEMeasurable.map_map_of_aemeasurable _
    measurable_subtypeVal.aemeasurable, map_comap_subtypeVal hs]
  rwa [map_comap_subtypeVal hs]

end Measurable

section Topological

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α] {μ : Measure α}

end Topological

section Interval

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [Preorder α] (μ : Measure α)
  (a b : α)

end Interval

end MeasureTheory.Measure

namespace MeasureTheory

section AEEq

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}

end AEEq

section Conull

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {s : Set α} {t : Set β}

end Conull

end MeasureTheory
