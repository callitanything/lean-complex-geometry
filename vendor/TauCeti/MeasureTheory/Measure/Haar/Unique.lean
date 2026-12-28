/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Measure/Haar/Unique.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Consequences of the uniqueness of Haar measure

A continuous group isomorphism into a second-countable locally compact group is nonsingular for
any Haar measures chosen on its source and target. Thus null sets can be transported between the
groups independently of the normalizations of their measures. Both multiplicative and additive
versions are provided.

This uses `MeasureTheory.Measure.absolutelyContinuous_isHaarMeasure` for the pushforward,
which is again a Haar measure.

A finite Haar measure lives on a compact group, where every finite left-invariant measure is a
multiple of it (`MeasureTheory.Measure.isMulInvariant_eq_smul_of_compactSpace`). Hence it is
determined by its total mass among left-invariant measures, and it is also right-invariant and
inversion-invariant. More generally, on any locally compact group, two regular (or inner regular,
with the first finite on compacts) left-invariant measures—the second a Haar measure—that agree on
a single set of positive finite measure are equal.

## Main results

* `ContinuousMulEquiv.quasiMeasurePreserving_haar`: a continuous group isomorphism
  is quasi measure preserving for Haar measures on its source and target.
* `ContinuousAddEquiv.quasiMeasurePreserving_addHaar`: the additive version.
* `MeasureTheory.Measure.haar_apply_le_haar_apply_iff`: two Haar measures on a second-countable
  locally compact group compare sets the same way, since they differ by a positive finite factor.
  The additive version is `MeasureTheory.Measure.addHaar_apply_le_addHaar_apply_iff`.
* `MeasureTheory.Measure.isMulLeftInvariant_eq_of_measure_univ_eq`: a left-invariant measure
  with the same total mass as a finite Haar measure coincides with it.
* `MeasureTheory.Measure.isMulLeftInvariant_eq_of_apply_eq`: a left-invariant measure that is
  finite on compacts and agrees with a Haar measure on a set of positive finite Haar measure
  coincides with it.
* `MeasureTheory.Measure.isMulLeftInvariant_eq_of_measure_eq_of_regular` and
  `MeasureTheory.Measure.isMulLeftInvariant_eq_of_measure_eq_of_innerRegular`: two regular (or
  inner regular) left-invariant measures—the second a Haar measure—that agree on a set of positive
  finite measure coincide.
* `MeasureTheory.Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure` and
  `MeasureTheory.Measure.isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure`: a finite Haar
  measure is right-invariant and inversion-invariant.
* `MonoidHom.map_haar_eq_self`: a continuous surjective endomorphism of a locally compact group
  preserves every finite Haar measure. The additive version is `AddMonoidHom.map_addHaar_eq_self`.
* `MeasureTheory.Measure.coe_haarScalarFactor_ne_zero`: the scalar factor between two Haar
  measures is nonzero as a real number. The additive version is
  `MeasureTheory.Measure.coe_addHaarScalarFactor_ne_zero`.

All of the `MeasureTheory.Measure` results above have additive versions.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

/-- A continuous group isomorphism into a second-countable locally compact group is nonsingular
for any Haar measures on its source and target. -/
@[to_additive
/-- A continuous additive equivalence into a second-countable locally compact group is nonsingular
for any additive Haar measures on its source and target. -/]
theorem ContinuousMulEquiv.quasiMeasurePreserving_haar {G H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    (e : G ≃ₜ* H) (μ : Measure G) (ν : Measure H)
    [IsHaarMeasure μ] [IsHaarMeasure ν] : QuasiMeasurePreserving e μ ν :=
  ⟨e.continuous.measurable.aemeasurable, absolutelyContinuous_isHaarMeasure (μ.map e) ν⟩

namespace MeasureTheory.Measure

section FiniteHaar

open Set

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

end FiniteHaar

end MeasureTheory.Measure

end
