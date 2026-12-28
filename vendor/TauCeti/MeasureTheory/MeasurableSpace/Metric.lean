/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/MeasurableSpace/Metric.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Function.SimpleFuncDense
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.UniformSpace.Cauchy
public import TauCeti.Topology.MetricSpace.SeparatedBalls
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Measurable discretization of pseudometric spaces

This file provides measurable maps onto finitely many points of a pseudometric space whose open
sets are measurable: a nearest-point projection onto any nonempty finite set, a finite
measurable approximation of a totally bounded space, and a measurable partition of a measurable
totally bounded set into finitely many small cells. Such a partition of a compact set
approximates a function continuous on a compact product uniformly by functions that are piecewise
constant in the first variable.

## Main statements

* `TauCeti.exists_measurable_edist_eq_infEDist` — a nonempty finite set carries a measurable
  nearest-point projection, sending every point to a point of the set at minimal distance.
* `TauCeti.exists_measurable_dist_lt` — a totally bounded pseudometric space admits a measurable map
  to a finite type whose indexed approximation point is uniformly close to every point.
* `TotallyBounded.exists_measurable_dist_lt` — a measurable totally bounded set is the union of
  finitely many measurable cells of small diameter, labelled by a measurable map that gives its
  complement a label of its own.
* `TotallyBounded.exists_measurable_partition_ball` — a measurable totally bounded set is the
  disjoint union of finitely many measurable pieces, each inside a small ball centred in the set.
* `IsCompact.exists_enorm_sub_sum_indicator_le` — a function continuous on a product of compact
  sets and zero outside it is uniformly close to a function that is piecewise constant in the
  first variable on a finite measurable partition, with values the slices at the centres.
* `TauCeti.measurable_ballIndex` — for points `θ i` with pairwise disjoint balls of radius `s`,
  the index of the ball containing a point is measurable, for an arbitrary index type.
* `TauCeti.measurable_nearestIndex` — for finitely many points `θ i` indexed by a nonempty linear
  order, the least index of a nearest point (`TauCeti.nearestIndex`, in
  `TauCeti.Topology.MetricSpace.NearestIndex`) is measurable.
-/

public section

noncomputable section

open Metric Set Function
open scoped ENNReal NNReal

namespace TauCeti

universe u

/-- **A measurable partition of a totally bounded set into pieces of small balls.** In a
pseudometric space whose open sets are measurable, a measurable totally bounded set `s` is, for
every `δ > 0`, the union of finitely many pairwise disjoint measurable pieces
`P i ⊆ s ∩ ball (c i) δ` with centres `c i ∈ s`. -/
theorem _root_.TotallyBounded.exists_measurable_partition_ball {X : Type u} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {s : Set X} (hs : TotallyBounded s)
    (hsm : MeasurableSet s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (c : Fin n → X) (P : Fin n → Set X), (∀ i, c i ∈ s) ∧
      (∀ i, MeasurableSet (P i)) ∧ (∀ i, P i ⊆ s ∩ ball (c i) δ) ∧
      Pairwise (Disjoint on P) ∧ ⋃ i, P i = s := by
  obtain ⟨T, hTs, hT, hcover⟩ := finite_approx_of_totallyBounded hs δ hδ
  have := hT.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin T
  set c : Fin n → X := fun i ↦ e.symm i
  set f : Fin n → Set X := fun i ↦ s ∩ ball (c i) δ
  have hf : ∀ i, MeasurableSet (f i) := fun i ↦ hsm.inter isOpen_ball.measurableSet
  refine ⟨n, c, disjointed f, fun i ↦ hTs (e.symm i).property, fun i ↦ ?_,
    fun i ↦ disjointed_subset f i, disjoint_disjointed f, ?_⟩
  · rw [disjointed_eq_inter_compl]
    exact (hf i).inter (.iInter fun j ↦ .iInter fun _ ↦ (hf j).compl)
  · rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun i ↦ inter_subset_left) fun x hx ↦ ?_
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover hx)
    exact mem_iUnion.2 ⟨e ⟨y, hy⟩, hx, by simpa [c] using hxy⟩

section NearestIndex

variable {ι Y : Type*} [PseudoMetricSpace Y] [Fintype ι] [Nonempty ι] [LinearOrder ι]

end NearestIndex

end TauCeti
