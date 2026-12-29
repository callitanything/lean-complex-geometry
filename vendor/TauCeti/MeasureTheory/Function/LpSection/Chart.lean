/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Function/LpSection/Chart.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.VectorBundle.Constructions
public import TauCeti.MeasureTheory.Function.LpSection.Basic

/-!
# `Lᵖ` sections in local coordinates

This file compares the spaces `Lᵖ(E, μ)` of sections of a vector bundle (`TauCeti.LpSection`)
with Mathlib's spaces `MeasureTheory.Lp` of functions with values in a fixed normed space, in three
situations.

* For the trivial bundle `Bundle.Trivial B F` over a normed space `F`, sections are
  functions `B → F` and `Lᵖ(Bundle.Trivial B F, μ) ≃ₗᵢ[𝕜] Lp F p μ` is the identity on
  representatives (`TauCeti.LpSection.trivialEquiv`).
* Over the base set of an atlas chart `e`, the Gram–Schmidt orthonormal frame of `e` (built from a
  basis `c` of the model fibre and an orthonormal basis `b` of an inner product space `V`) gives a
  linear isometry `Lᵖ(E, μ|_U) ≃ₗᵢ[𝕜] Lp V p μ|_U`, `U = e.baseSet`, reading sections in the frame
  (`Bundle.Trivialization.orthonormalLpSectionEquiv`).
* The coordinates of an arbitrary atlas chart `e` give a continuous linear equivalence
  `Lᵖ(E, μ|_U) ≃L[𝕜] Lp F p μ|_U` on any measurable `U ⊆ e.baseSet` on which the fibre norms are
  uniformly comparable to the norm of `F`, that is `‖e.symm x v‖ ≤ C ‖v‖` and
  `‖v‖ ≤ C' ‖e.symm x v‖` for `x ∈ U` (`Bundle.Trivialization.lpSectionEquivOfBounds`). Such bounds
  are not available on the whole chart in general: for the trivial line bundle over `(0, 1)` with
  its standard metric, read in the chart whose frame at `x` is `x • 1`, the lower bound forces
  `C' ≥ 1 / x` for every `x`.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Module
open scoped Topology InnerProductSpace ENNReal NNReal

variable {𝕜 B : Type*} [RCLike 𝕜] [TopologicalSpace B] [MeasurableSpace B]
  [OpensMeasurableSpace B] [SecondCountableTopology B] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {μ : Measure B}

namespace TauCeti

section Trivial

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace LpSection

end LpSection

end Trivial

end TauCeti

namespace Bundle.Trivialization

open TauCeti

section Unitary

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [ContinuousFiberNorm F E] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
  (e : Trivialization F (π F E)) [MemTrivializationAtlas e] (c : Basis ι 𝕜 F)
  (b : OrthonormalBasis ι 𝕜 V)

end Unitary

section Bounds

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
  (e : Trivialization F (π F E)) [MemTrivializationAtlas e] {U : Set B} (hU : MeasurableSet U)
  (hUe : U ⊆ e.baseSet) (C C' : ℝ≥0) (hC : ∀ x ∈ U, ∀ v : F, ‖e.symm x v‖ ≤ C * ‖v‖)
  (hC' : ∀ x ∈ U, ∀ v : F, ‖v‖ ≤ C' * ‖e.symm x v‖)

omit [SecondCountableTopology B] [Fact (1 ≤ p)] [ContinuousFiberNorm F E] in
include hU hUe hC' in
/-- Coordinates in `e` of a measurable section with `p`-integrable fibre norm, on a set where the
fibre norms dominate the norm of the model fibre, are `p`-integrable. -/
theorem memLp_coord_of_bound {s : ∀ x, E x}
    (hs : AEStronglyMeasurableSection 𝕜 F (μ.restrict U) s)
    (hsp : MemLp (fun x ↦ ‖s x‖) p (μ.restrict U)) :
    MemLp (fun x ↦ (e ⟨x, s x⟩).2) p (μ.restrict U) := by
  refine hsp.of_le_mul (c := C') ?_ ?_
  · have h := hs.aestronglyMeasurable_coord e
    rwa [Measure.restrict_restrict e.open_baseSet.measurableSet, inter_eq_right.2 hUe] at h
  · filter_upwards [ae_restrict_mem hU] with x hx
    simpa only [norm_norm, e.symm_apply_apply_mk (hUe hx)] using hC' x hx (e ⟨x, s x⟩).2

end Bounds

end Bundle.Trivialization
