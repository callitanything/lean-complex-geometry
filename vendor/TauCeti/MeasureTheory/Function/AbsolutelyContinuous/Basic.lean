/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Function/AbsolutelyContinuous/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Topology.MetricSpace.Kuratowski

/-!
# Absolutely continuous curves in pseudometric spaces

Mathlib defines `AbsolutelyContinuousOnInterval f a b` for maps `f : ℝ → X` into an arbitrary
pseudometric space, but states continuity (`AbsolutelyContinuousOnInterval.continuousOn`) and
bounded variation (`AbsolutelyContinuousOnInterval.boundedVariationOn`) only for maps into a
seminormed additive group. This file supplies both for an arbitrary pseudometric target, as needed
for curves in metric spaces which are not normed, such as spaces of probability measures with a
Wasserstein distance.

Both are transferred from the normed case along the Fréchet–Kuratowski embedding
`TauCeti.kuratowskiEmbedding` of a pseudometric space into the bounded continuous real functions
on it. This embedding is an isometry, so it preserves absolute continuity, continuity and
variation.

## Main results

* `AbsolutelyContinuousOnInterval.continuousOn'`: an absolutely continuous curve in a pseudometric
  space is continuous on its interval.
* `AbsolutelyContinuousOnInterval.aemeasurable_restrict_Ioc`: an absolutely continuous curve is
  almost everywhere measurable on its ordered half-open parameter interval for any measure.
* `AbsolutelyContinuousOnInterval.boundedVariationOn'`: an absolutely continuous curve in a
  pseudometric space has bounded variation on its interval.
* `AbsolutelyContinuousOnInterval.prodMk`: a pair of absolutely continuous curves is an absolutely
  continuous curve in the product.
* `LocallyLipschitz.absolutelyContinuousOnInterval`: a locally Lipschitz curve is absolutely
  continuous on every compact interval.
-/

public section

open Set

namespace AbsolutelyContinuousOnInterval

variable {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {a b : ℝ}

/-- An absolutely continuous curve in a pseudometric space is continuous on its interval. This
generalizes `AbsolutelyContinuousOnInterval.continuousOn` from seminormed groups to pseudometric
spaces. -/
theorem continuousOn' (hγ : AbsolutelyContinuousOnInterval γ a b) : ContinuousOn γ (uIcc a b) :=
  have he := TauCeti.isometry_kuratowskiEmbedding (γ a)
  he.isUniformInducing.isInducing.continuousOn_iff.2
    (he.lipschitzWith.comp_absolutelyContinuousOnInterval hγ).continuousOn

end AbsolutelyContinuousOnInterval
