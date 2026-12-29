/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Measure/Haar/EuclideanSpace.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Additive Haar measures on Euclidean space and Lebesgue measure on `ι → ℝ`

Every additive Haar measure `μ` on `EuclideanSpace ℝ ι` is a positive finite multiple `a • volume`
of the volume measure, and `ofLp` carries the volume measure to Lebesgue measure on `ι → ℝ`. So
`ofLp` carries `μ` to `a • volume`, and `μ` gives the preimage under `ofLp` of a set `S ⊆ ι → ℝ`
the measure `a * volume S`. In particular a cube, the preimage of a sup-norm closed ball, can be
compared with the concentric Euclidean ball: the cube of half-side `r` has measure at most `√nⁿ`
times that of the Euclidean ball of radius `r`, since that ball contains the cube of half-side
`r / √n`.

## Main results

* `EuclideanSpace.exists_map_toLp_symm_eq_smul`: an additive Haar measure is carried by `ofLp` to
  a positive finite multiple of Lebesgue measure.
* `EuclideanSpace.measure_preimage_ofLp`: the measure of a preimage under `ofLp`.
* `EuclideanSpace.measure_preimage_ofLp_closedBall`, `EuclideanSpace.measure_preimage_ofLp_ball`:
  the measure of a cube.
* `EuclideanSpace.measure_preimage_ofLp_closedBall_le`: a cube has measure at most `√nⁿ` times
  that of the Euclidean ball of the same radius.
* `EuclideanSpace.measurePreserving_consEquivL`: splitting off the first coordinate identifies the
  volume of `ℝⁿ⁺¹` with the product of the volumes of `ℝ` and `ℝⁿ`.
* `TauCeti.measurePreserving_euclideanPlaneEquivProd`: the coordinates of the Euclidean plane
  identify its volume with the product of Lebesgue measures on `ℝ × ℝ`.
* `TauCeti.measurePreserving_euclideanSpaceEquivProd`: splitting off the `i`-th coordinate,
  `TauCeti.euclideanSpaceEquivProd i`, identifies the volume of `ℝⁿ⁺¹` with the product of the
  volumes of `ℝ` and `ℝⁿ`.
* `TauCeti.euclideanSpaceEquivProd_symm_eq_add_smul_single`: along its first argument, the inverse
  chart is the coordinate line in the direction of the `i`-th basis vector.
* `TauCeti.integrable_comp_euclideanSpaceEquivProd_symm`: integrable functions stay integrable in
  these coordinates.
* `TauCeti.lintegral_eq_lintegral_euclideanSpaceEquivProd_symm`,
  `TauCeti.integral_eq_integral_euclideanSpaceEquivProd_symm`: Fubini's theorem in these
  coordinates, integrating first along the `i`-th coordinate line.
-/

public section

open MeasureTheory Metric WithLp
open scoped ENNReal

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι]

end EuclideanSpace

namespace TauCeti

open MeasureTheory EuclideanSpace

/-- The coordinates `(xᵢ, (x_j)_{j ≠ i})` of a point `x` of `ℝⁿ⁺¹`, splitting off the `i`-th
coordinate, as a measurable equivalence onto `ℝ × ℝⁿ`. It preserves volume
(`TauCeti.measurePreserving_euclideanSpaceEquivProd`). -/
noncomputable def euclideanSpaceEquivProd {n : ℕ} (i : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × (Fin n → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i)

@[simp]
theorem euclideanSpaceEquivProd_symm_apply {n : ℕ} (i : Fin (n + 1)) (p : ℝ × (Fin n → ℝ)) :
    (euclideanSpaceEquivProd i).symm p = WithLp.toLp 2 (i.insertNth p.1 p.2) := by
  simp [euclideanSpaceEquivProd, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

/-- Splitting off the `i`-th coordinate carries the volume of `ℝⁿ⁺¹` to the product of the volumes
of `ℝ` and `ℝⁿ`. -/
theorem measurePreserving_euclideanSpaceEquivProd {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (euclideanSpaceEquivProd i) volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) i).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1)))

end TauCeti
