/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Operator/Surjective.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IsOpenUnits
import TauCeti.Topology.ConnectedComponents

/-!
# Stability of surjectivity under small perturbations

An additive endomorphism of a complete normed group that is uniformly closer than `1` to the
identity is surjective, by the contraction mapping principle; the next two results reduce to it.

Surjectivity onto a finite-dimensional space is stable under small perturbations in the operator
norm: the surjective maps form an open subset of the space of continuous linear maps. The source
is an arbitrary seminormed space over a complete nontrivially normed field. Between Banach spaces
the surjective maps form an open subset as well, since a surjection has a bounded nonlinear right
inverse by the open mapping theorem.

Surjectivity onto a complete normed group is stable under perturbations that are small relative
to the map itself. If `Q` is a surjective linear map from a module `D` over any semiring into a
complete normed group and `‖K z‖ ≤ θ * ‖Q z‖` for every `z` with `θ < 1`, then `Q + K` is
surjective: `K` factors as `S ∘ Q` with `S` additive and `‖S y‖ ≤ θ * ‖y‖`, and
`Q + K = (id + S) ∘ Q` with `id + S` within `θ` of the identity. No topology on `D` is needed,
which is what makes the statement usable for operators defined on the domain of an unbounded
operator.

Mathlib records the companion fact that a surjective continuous linear map between Banach spaces
is an open map, in `ContinuousLinearMap.isOpenMap`; the openness proved here is openness of the
locus of such maps inside `E →L[𝕜] F`, not of any one of them.

## Main results

* `TauCeti.surjective_of_norm_sub_apply_le`: an additive endomorphism of a complete normed
  group (for instance a linear map over any ring) uniformly closer than `1` to the identity is
  surjective.
* `TauCeti.isOpen_setOf_surjective`: surjectivity onto a finite-dimensional space is an open
  condition on continuous linear maps.
* `TauCeti.isOpen_setOf_surjective_of_completeSpace`: surjectivity between Banach spaces is an
  open condition on continuous linear maps.
* `LinearMap.surjective_add_of_norm_le`: a surjective linear map into a complete normed group
  stays surjective under a perturbation bounded by `θ < 1` times the map.
* `ContinuousLinearMap.surjective_of_comp_eq_id`: a continuous linear map with a continuous linear
  right inverse is onto.
* `ContinuousLinearMap.surjective_of_norm_sub_lt_inv_rightInverse`: a perturbation smaller than
  the reciprocal bound of a given bounded nonlinear right inverse stays surjective.
* `ContinuousLinearMap.projKerOfRightInverse_comp_ker_subtypeL_injective`: if `A` has a bounded
  linear right inverse `Q`, the projection `ξ ↦ ξ - Q (A ξ)` onto the kernel of `A` is injective
  on the kernel of every `A'` with `‖Q‖ ‖A' - A‖ < 1`.
* `ContinuousLinearMap.projKerOfRightInverse_comp_ker_subtypeL_bijective`: if moreover `A'` has a
  bounded linear right inverse `Q'` with `‖Q'‖ ‖A' - A‖ < 1` and the kernel of `A'` is
  finite-dimensional, this projection is a linear isomorphism between the two kernels.
* `ContinuousLinearMap.exists_rightInverse_of_norm_comp_sub_id_lt` and its special case
  `ContinuousLinearMap.exists_rightInverse_of_norm_comp_sub_id_le_half`: an approximate bounded
  linear right inverse, with `‖T ∘ Q₀ - id‖ < 1`, corrects to an exact one.
* `ContinuousLinearMap.exists_rightInverse_of_norm_sub_mul_le_half`: a perturbation `T` of an
  operator `T₀` with a right inverse `Q₀`, with `‖T - T₀‖ ‖Q₀‖ ≤ 1 / 2`, has a right inverse of
  norm at most `2 ‖Q₀‖`.
* `ContinuousLinearMap.eventually_exists_rightInverse_norm_le` and
  `ContinuousLinearMap.exists_eventually_nhdsSet_rightInverse_norm_le`: along a continuous family
  of operators, right inverses persist near a point with twice the norm, and over a compact set of
  parameters they can be chosen with norms bounded by one constant.
* `ContinuousLinearMap.exists_tendsto_mem_ker_of_comp_eq_id` and
  `ContinuousLinearMap.exists_tendsto_mem_ker_of_surjective`: near an operator with a bounded
  linear right inverse, for instance a surjection onto a finite-dimensional space, every vector of
  its kernel is a limit of vectors of the kernels of nearby operators.
* `ContinuousLinearMap.exists_basis_tendsto_mem_ker_of_surjective`: near a surjection onto a
  finite-dimensional space with a one-dimensional kernel, a basis vector of that kernel and its
  negative are limits of nonzero vectors of the kernels of nearby operators.
* `ContinuousLinearMap.surjective_coprod_toSpanSingleton_iff`: a continuous linear map extended
  by the line through a vector is surjective exactly when its range and the vector span the
  target.
* `ContinuousLinearMap.range_comp_sub_smulRight_sup_span_eq_top`: for a surjective `L`, the range
  of `L ∘ (1 - ℓ.smulRight u)` (the restriction of `L` to `ker ℓ` when `ℓ u = 1`) together with
  `L u` spans the target.
-/

public section

open Function

namespace TauCeti

section ContractingPerturbation

variable {M F : Type*} [NormedAddCommGroup M] [CompleteSpace M] [FunLike F M M]
  [AddMonoidHomClass F M M]

/-- On a complete normed group, an additive endomorphism `v` with `‖x - v x‖ ≤ c * ‖x‖` for some
`c < 1` is surjective: `v s = y` for the fixed point `s` of the contraction `x ↦ x - v x + y`.
This applies in particular to linear and continuous linear endomorphisms over any ring. -/
theorem surjective_of_norm_sub_apply_le {v : F} {c : ℝ} (hc : c < 1)
    (h : ∀ x, ‖x - v x‖ ≤ c * ‖x‖) : Surjective v := by
  intro y
  have hf : ContractingWith (Real.toNNReal c) (fun x ↦ x - v x + y) :=
    ⟨Real.toNNReal_lt_one.mpr hc, LipschitzWith.of_dist_le' fun x z ↦ by
      simpa [dist_eq_norm, map_sub, sub_sub_sub_comm] using h (x - z)⟩
  have hs : _ - _ + y = _ := hf.fixedPoint_isFixedPt
  rw [sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj] at hs
  exact ⟨_, hs.symm⟩

end ContractingPerturbation

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- Surjectivity onto a finite-dimensional space is an open condition on continuous linear
maps. -/
theorem isOpen_setOf_surjective : IsOpen {A : E →L[𝕜] F | Surjective A} := by
  have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
  rw [Metric.isOpen_iff]
  rintro A (hA : Surjective A)
  obtain ⟨R, hAR⟩ := A.exists_rightInverse_of_surjective (A.range_eq_top_of_surjective hA)
  have hAR (y : F) : A (R y) = y := by simpa using DFunLike.congr_fun hAR y
  refine ⟨(‖R‖ + 1)⁻¹, by positivity, fun B hB ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hB
  have hlt : ‖B - A‖ * ‖R‖ < 1 := calc
    ‖B - A‖ * ‖R‖ ≤ ‖B - A‖ * (‖R‖ + 1) := by gcongr; linarith
    _ < (‖R‖ + 1)⁻¹ * (‖R‖ + 1) := by gcongr
    _ = 1 := inv_mul_cancel₀ (by positivity)
  -- Since `A ∘ R = id`, the endomorphism `B ∘ R` of `F` is within `‖B - A‖ * ‖R‖ < 1` of the
  -- identity, hence onto.
  have hBR : Surjective (B.comp R) := surjective_of_norm_sub_apply_le hlt fun y ↦ calc
    ‖y - B.comp R y‖ = ‖(B - A) (R y)‖ := by
      rw [norm_sub_rev, ContinuousLinearMap.comp_apply, sub_apply, hAR]
    _ ≤ ‖B - A‖ * (‖R‖ * ‖y‖) := (B - A).le_opNorm_of_le (R.le_opNorm y)
    _ = ‖B - A‖ * ‖R‖ * ‖y‖ := (mul_assoc _ _ _).symm
  rw [ContinuousLinearMap.coe_comp] at hBR
  exact hBR.of_comp

end TauCeti

namespace LinearMap

variable {R D Y : Type*} [Semiring R] [AddCommGroup D] [Module R D]
  [NormedAddCommGroup Y] [Module R Y] [CompleteSpace Y]

end LinearMap

namespace ContinuousLinearMap

open Filter Set Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A perturbation smaller than the reciprocal bound of a nonlinear right inverse stays onto.
No complement to the kernel is needed. -/
theorem surjective_of_norm_sub_lt_inv_rightInverse [CompleteSpace E]
    (T S : E →L[𝕜] F) (R : T.NonlinearRightInverse)
    (h : ‖S - T‖ < (R.nnNorm : ℝ)⁻¹) : Function.Surjective S := by
  have ha : ApproximatesLinearOn (S : E → F) T univ ‖S - T‖₊ := by
    intro x _ y _
    have he : S x - S y - T (x - y) = (S - T) (x - y) := by
      simp only [map_sub, sub_apply]
      abel
    rw [he]
    exact (S - T).le_opNorm _
  have hnn : ‖S - T‖₊ < R.nnNorm⁻¹ := by exact_mod_cast h
  have hopen : IsOpen (Set.range S) := by
    simpa only [image_univ] using ha.open_image R isOpen_univ (Or.inr hnn)
  apply LinearMap.range_eq_top.1
  apply Submodule.eq_top_of_nonempty_interior'
  rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe, hopen.interior_eq]
  exact ⟨0, 0, map_zero S⟩

end ContinuousLinearMap

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

end TauCeti
