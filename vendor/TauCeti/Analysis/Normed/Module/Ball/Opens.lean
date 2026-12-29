/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Module/Ball/Opens.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Open domains defined by the norm

The open unit ball `Metric.ball 0 1` of a normed space `F`, bundled as an element of
`TopologicalSpace.Opens F` (`TauCeti.unitBallOpens`), so that it can serve as the domain of
function spaces indexed by open sets. For a real normed space it is convex, and its closure is the
closed unit ball. The exterior of a closed ball about the origin and the punctured space are
also bundled as open subsets.

## Main declarations

* `TauCeti.unitBallOpens`: the open unit ball, as an open subset.
* `TauCeti.normExterior`: the complement of a closed ball about the origin.
* `TauCeti.puncturedSpace`: the complement of the origin.
* `TauCeti.isBounded_unitBallOpens`, `TauCeti.unitBallOpens_subset_closedBall`,
  `TauCeti.measure_unitBallOpens_ne_zero`: it is bounded, contained in the closed unit ball, and
  has positive measure for any measure positive on open sets.
* `TauCeti.convex_unitBallOpens`, `TauCeti.closure_unitBallOpens`,
  `TauCeti.frontier_unitBallOpens`: in a real normed space it is convex, with closure the closed
  unit ball (`TauCeti.mem_closure_unitBallOpens`) and frontier the unit sphere.
-/

public section

open Metric Set TopologicalSpace

namespace TauCeti

section Punctured

variable (F : Type*) [TopologicalSpace F] [T1Space F] [Zero F]

/-- The punctured space `F ∖ {0}`, as an open subset of `F`. -/
def puncturedSpace : Opens F :=
  ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The underlying set of the punctured space is the complement of the origin. -/
@[simp]
theorem coe_puncturedSpace : (puncturedSpace F : Set F) = {0}ᶜ := by
  rw [puncturedSpace, Opens.coe_mk]

variable {F} in
/-- Points in the punctured space are precisely the nonzero points. -/
@[simp]
theorem mem_puncturedSpace {v : F} : v ∈ puncturedSpace F ↔ v ≠ 0 := by
  rw [← SetLike.mem_coe, coe_puncturedSpace, mem_compl_iff, mem_singleton_iff]

end Punctured

variable (F : Type*) [NormedAddCommGroup F]

/-- The exterior of the closed ball of radius `R` about the origin. -/
def normExterior (R : ℝ) : Opens F :=
  ⟨(closedBall (0 : F) R)ᶜ, isClosed_closedBall.isOpen_compl⟩

/-- The underlying set of the exterior is the complement of the closed ball. -/
@[simp]
theorem coe_normExterior (R : ℝ) :
    (normExterior F R : Set F) = (closedBall (0 : F) R)ᶜ := by
  rw [normExterior, Opens.coe_mk]

/-- Membership in the exterior is the strict lower bound on the norm. -/
@[simp]
theorem mem_normExterior {R : ℝ} (x : F) :
    x ∈ normExterior F R ↔ R < ‖x‖ := by
  rw [← SetLike.mem_coe, coe_normExterior, mem_compl_iff, mem_closedBall_zero_iff, not_le]

variable {F} in
/-- A point outside a closed ball of nonnegative radius has positive norm. -/
theorem norm_pos_of_mem_normExterior {R : ℝ} (hR : 0 ≤ R) {x : F}
    (hx : x ∈ normExterior F R) : 0 < ‖x‖ :=
  hR.trans_lt ((mem_normExterior F x).mp hx)

variable {F} in
/-- The exterior of a closed ball of nonnegative radius lies in the punctured space. -/
theorem normExterior_le_puncturedSpace {R : ℝ} (hR : 0 ≤ R) :
    normExterior F R ≤ puncturedSpace F :=
  fun _ hx ↦ mem_puncturedSpace.mpr (norm_pos_iff.mp (norm_pos_of_mem_normExterior hR hx))

variable [NormedSpace ℝ F]

end TauCeti
