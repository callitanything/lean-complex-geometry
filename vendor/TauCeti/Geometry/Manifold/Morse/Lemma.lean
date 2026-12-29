/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Morse/Lemma.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TauCeti.Geometry.Manifold.Morse.Bott.Chart.Basic
public import TauCeti.Geometry.Manifold.Morse.Index
public import TauCeti.LinearAlgebra.Pi
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Analysis.Calculus.Morse.LocalNormalForm
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# The Morse lemma on a smooth manifold

At a nondegenerate critical point `x` of a smooth function `f` on a boundaryless smooth manifold
modelled on a finite-dimensional real normed space `E`, there is a chart of the maximal atlas,
centred at `x`, in which `f` is a nondegenerate quadratic form: after a linear change of
coordinates `L : E ≃ (Fin n → ℝ)`,

`f y = f x + (1/2) Σᵢ wᵢ (L (ψ y))ᵢ²`, with every `wᵢ = ±1`,

and the number of negative weights is the manifold Morse index of `f` at `x`. Such a chart is
recorded as a `TauCeti.MorseChart`. It is a Morse–Bott chart (`TauCeti.MorseBottChart`) all of
whose weights are nonzero, so the chart calculus of Morse–Bott charts (the quadratic normal form
`TauCeti.MorseBottChart.quadratic`, its derivative, and the smoothness of `f` on the chart) applies
to it. A Morse chart puts the function in quadratic form; it is
used to choose an adapted pseudo-gradient field that is linear near the critical point, whose
stable and unstable manifolds are then studied.

## Main declarations

* `TauCeti.MorseChart`: a chart centred at a critical point in which the function is a diagonal
  nondegenerate quadratic form.
* `TauCeti.MorseChart.ext`: a Morse chart is determined by its chart, coordinates and weights.
* `TauCeti.MorseChart.restr`: the restriction of a Morse chart to an open neighbourhood of its
  centre.
* `TauCeti.MorseChart.splitCoord`: the coordinates of a Morse chart, split by the sign of the
  weight.
* `TauCeti.MorseChart.splitCoordL`: the split coordinates as a continuous linear equivalence of
  the model.
* `TauCeti.MorseChart.continuousAt_splitCoord_coord_toChart` and
  `TauCeti.MorseChart.continuousAt_toChart_symm_coord_symm_splitCoord_symm`: the split coordinates
  of the points of the chart, and the points of the chart with given split coordinates, depend
  continuously on each other.
* `TauCeti.MorseChart.max_norm_fst_norm_snd_splitCoord`: the sup norm of the coordinates is the
  larger of the norms of the two factors of the split coordinates.
* `TauCeti.MorseChart.norm_fst_splitCoord_eq_norm_of_snd_eq_zero`,
  `TauCeti.MorseChart.norm_snd_splitCoord_eq_norm_of_fst_eq_zero`: on a coordinate plane, the sup
  norm of the coordinates is the norm of the other factor of the split coordinates.
* `TauCeti.MorseChart.apply_toChart_symm_coord_symm_splitCoord_symm`: the Morse normal form in
  split coordinates.
* `TauCeti.MorseChart.lt_apply_of_norm_fst_eq`, `TauCeti.MorseChart.apply_lt_of_norm_snd_eq`: `f`
  is above `f x` where the contracting split coordinate dominates and below `f x` where the
  expanding one dominates.
* `TauCeti.MorseChart.finrank_snd_splitCoord` and
  `TauCeti.MorseChart.finrank_fst_splitCoord_add_manifoldMorseIndex`: the expanding factor of the
  split coordinates has dimension the Morse index, and the contracting factor the complementary
  dimension.
* `TauCeti.MorseChart.toMorseBottChart_restr` and `TauCeti.MorseChart.toMorseBottChart_neg`: the
  underlying Morse–Bott chart of a restricted or negated Morse chart.
* `TauCeti.MorseChart.neg`: a Morse chart for `f` is a Morse chart for `-f`, with the opposite
  weights.
* `TauCeti.IsManifoldNondegenerateCriticalPoint.nonempty_morseChart`: the Morse lemma on a
  manifold, for a function smooth near the critical point.
* `TauCeti.IsMorse.nonempty_morseChart`: every critical point of a Morse function has a Morse
  chart.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Theorem 1.3.1.
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f : M → ℝ} {x : M}

variable (E) in
/-- A **Morse chart** for `f` at `x`: a chart of the maximal atlas, centred at `x`, together with
a linear change of coordinates `L : E ≃ (Fin n → ℝ)` and weights `wᵢ = ±1`, such that on the source
of the chart `f y = f x + (1/2) Σᵢ wᵢ (L (ψ y))ᵢ²`. The number of negative weights is the manifold
Morse index of `f` at `x`. It is a Morse–Bott chart all of whose weights are nonzero. -/
structure MorseChart (f : M → ℝ) (x : M) extends MorseBottChart E f x where
  weight_eq_neg_one_or_eq_one : ∀ i, weight i = -1 ∨ weight i = 1
  weight_eq_neg_one_or_eq_zero_or_eq_one i := (weight_eq_neg_one_or_eq_one i).imp_right .inr
  ncard_weight_neg : {i | weight i < 0}.ncard = manifoldMorseIndex 𝓘(ℝ, E) f x

namespace MorseChart

variable (φ : MorseChart E f x) {s : Set M} (hs : IsOpen s) (hx : x ∈ s)

section SplitBox

variable {φ}

end SplitBox

variable [FiniteDimensional ℝ E]

end MorseChart

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **The Morse lemma on a manifold.** At a nondegenerate critical point `x` of a function `f`
that is smooth at every point of a neighbourhood of `x`, on a manifold modelled on a
finite-dimensional real normed space `E`, there is a Morse chart: a chart `ψ` of the maximal atlas,
centred at `x`, and a linear change of coordinates `L : E ≃ (Fin n → ℝ)` such that on the source
of `ψ`

`f y = f x + (1/2) Σᵢ wᵢ (L (ψ y))ᵢ²`,

where every weight `wᵢ` is `-1` or `1` and the number of negative weights is the manifold Morse
index of `f` at `x`. -/
theorem IsManifoldNondegenerateCriticalPoint.nonempty_morseChart
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ f y)
    (h : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f x) : Nonempty (MorseChart E f x) := by
  obtain ⟨s, hfs, hsopen, hxs⟩ := _root_.eventually_nhds_iff.1 hf
  replace hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f s := fun y hy ↦ (hfs y hy).contMDiffWithinAt
  set c := chartAt E x with hc
  set g : E → ℝ := f ∘ (extChartAt 𝓘(ℝ, E) x).symm with hgdef
  set a : E := extChartAt 𝓘(ℝ, E) x x
  set U := (extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' s
  have hU : IsOpen U := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) hsopen
  have haU : a ∈ U := ⟨mem_extChartAt_target x, by
    rw [mem_preimage, extChartAt_to_inv]
    exact hxs⟩
  have hg : ContDiffOn ℝ ∞ g U :=
    (hf.comp ((contMDiffOn_extChartAt_symm x).mono inter_subset_left)
      fun _ hz ↦ hz.2).contDiffOn
  have h' : IsNondegenerateCriticalPoint g a := (isManifoldNondegenerateCriticalPoint_iff _).1 h
  obtain ⟨φ, -, haφ, hφa, hφ, hφsymm, hφg⟩ :=
    h'.exists_morse_chart_of_contDiffOn (n := ⊤) (hU.mem_nhds haU)
      (by simpa [← one_add_one_eq_two, ← add_assoc] using hg) (by simp)
  obtain ⟨w, hw, ⟨e⟩⟩ := h'.exists_hessianQuadraticForm_equivalent_weightedSumSquares
  have hext : ∀ y, extChartAt 𝓘(ℝ, E) x y = c y := fun y ↦ by simp [hc]
  have hleft : ∀ y ∈ c.source, g (c y) = f y := fun y hy ↦ by
    have hy' : y ∈ (extChartAt 𝓘(ℝ, E) x).source := by simpa [hc] using hy
    simp only [hgdef, comp_apply, ← hext, (extChartAt 𝓘(ℝ, E) x).left_inv hy']
  have hxc : x ∈ c.source := mem_chart_source E x
  have hca : c x = a := (hext x).symm
  refine ⟨{
    toChart := c.trans φ
    mem_maximalAtlas := ?_
    mem_source := ?_
    apply_self := ?_
    coord := e.toLinearEquiv
    weight := w
    weight_eq_neg_one_or_eq_one := hw
    eq_quadratic := ?_
    ncard_weight_neg := ?_ }⟩
  · rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
    constructor
    · exact hφ.contMDiffOn.comp (contMDiffOn_chart.mono fun y hy ↦ hy.1) fun y hy ↦ hy.2
    · exact contMDiffOn_chart_symm.comp (hφsymm.contMDiffOn.mono fun y hy ↦ hy.1)
        fun y hy ↦ hy.2
  · refine ⟨hxc, ?_⟩
    rw [mem_preimage, OpenPartialHomeomorph.symm_symm, hca]
    exact haφ
  · simp [hca, hφa]
  · intro y hy
    have hy1 : y ∈ c.source := hy.1
    have hy2 : c y ∈ φ.source := hy.2
    have hfx : g a = f x := by rw [← hca]; exact hleft x hxc
    rw [← hleft y hy1, hφg (c y) hy2, hfx]
    have hQ := e.map_app (φ (c y))
    rw [hessianQuadraticForm_apply] at hQ
    rw [← hQ, QuadraticMap.weightedSumSquares_apply]
    simp [sq]
  · rw [manifoldMorseIndex_def, morseIndex_def]
    exact (QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨e⟩).symm

end TauCeti
