/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Measure/Comap.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Pullbacks of measures and injectivity of pushforwards

Pulling a measure back along a measurable embedding `g` and then along an arbitrary map `f` is the
same as pulling it back along `g ∘ f`. Mathlib's `MeasureTheory.Measure.comap_comap` needs a
measurable-image hypothesis on `f`; strengthening `g` to a measurable embedding removes every
hypothesis on `f`, which allows iterated pullbacks along maps such as arbitrary subtype inclusions.

A measure that is finite on compact sets restricts to a finite measure on every compact subspace,
such as a closed ball of a proper space.

Pushforward along a map that induces the domain measurable space is injective on measures
(`MeasureTheory.Measure.map_injective_of_comap`). This lets equalities of laws be pulled back
along maps such as the underlying-measure map of point measures.

## Main declarations

* `MeasurableEmbedding.comap_comap`: `(μ.comap g).comap f = μ.comap (g ∘ f)` for a measurable
  embedding `g` and any `f`.
* `MeasureTheory.Measure.isFiniteMeasure_comap_subtypeVal`: the pullback of a measure finite on
  compact sets to a compact subspace is finite.
-/

public section

open MeasureTheory Set

namespace MeasurableEmbedding

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {g : β → γ}

end MeasurableEmbedding

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α] {μ : Measure α}
  [IsFiniteMeasureOnCompacts μ]

/-- The pullback of a measure that is finite on compact sets to a compact subspace is finite. -/
instance isFiniteMeasure_comap_subtypeVal {s : Set α} [CompactSpace s] :
    IsFiniteMeasure (μ.comap ((↑) : s → α)) :=
  ⟨(comap_apply_le _ _ nullMeasurableSet_univ).trans_lt (by
    rw [image_univ, Subtype.range_coe]
    exact (isCompact_iff_compactSpace.2 ‹_›).measure_lt_top)⟩

end MeasureTheory.Measure
