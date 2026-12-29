/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Convex/CoordinateSimplex.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# The coordinate simplex as a convex body

The coordinate simplex is the set of nonnegative coordinate vectors with total mass at most
one. Unlike the barycentric simplex, it is full dimensional: the missing mass is the
coordinate of its vertex at the origin. Its frontier consists of the points with a zero
coordinate or total mass one. This identifies the proper barycentric faces with a geometric
boundary, and allows Mathlib's convex-body rescaling theorem to identify that boundary with
a round sphere. Affine vertex swaps transport the neighbourhood of the origin to the
neighbourhoods of the other vertices.

Reference: C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*,
Chapter 2. The sphere identification uses Mathlib's
`exists_homeomorph_image_interior_closure_frontier_eq_unitBall` by Yury Kudryashov.
-/

public section

open Set Metric Topology

namespace TauCeti

variable (ι : Type*) [Fintype ι]

/-- The full-dimensional simplex spanned by the origin and the coordinate unit vectors. -/
def coordinateSimplex : Set (ι → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- Membership in the coordinate simplex is nonnegativity and a bound on total mass. -/
@[simp]
theorem mem_coordinateSimplex (x : ι → ℝ) :
    x ∈ coordinateSimplex ι ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 := (Iff.rfl)

section VertexSwap

variable {ι}

end VertexSwap

/-- The coordinate simplex is convex. -/
theorem convex_coordinateSimplex : Convex ℝ (coordinateSimplex ι) := by
  rw [coordinateSimplex, ofPred_and, ofPred_forall]
  exact (convex_iInter fun i => convex_halfSpace_ge (LinearMap.proj i).isLinear 0).inter <| by
    simpa using convex_halfSpace_le (∑ i, (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)).isLinear 1

/-- The coordinate simplex is closed. -/
theorem isClosed_coordinateSimplex : IsClosed (coordinateSimplex ι) := by
  rw [coordinateSimplex, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (by fun_prop) continuous_const)

/-- Every coordinate of a point of the simplex lies in the unit interval. -/
theorem coordinateSimplex_subset_Icc : coordinateSimplex ι ⊆ Icc 0 1 := by
  intro x hx
  exact ⟨hx.1, fun i => (Finset.single_le_sum (fun j _ => hx.1 j)
    (Finset.mem_univ i)).trans hx.2⟩

/-- The coordinate simplex is compact, including in dimension zero. -/
theorem isCompact_coordinateSimplex : IsCompact (coordinateSimplex ι) :=
  isCompact_Icc.of_isClosed_subset (isClosed_coordinateSimplex ι)
    (coordinateSimplex_subset_Icc ι)

/-- The interior of the coordinate simplex consists of positive vectors with mass less than
one. -/
theorem interior_coordinateSimplex : interior (coordinateSimplex ι) =
    {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1} := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [coordinateSimplex]
  classical
  let S : (ι → ℝ) →L[ℝ] ℝ := ∑ i, ContinuousLinearMap.proj i
  have hS : Function.Surjective S := fun r => ⟨Pi.single (Classical.arbitrary ι) r, by simp [S]⟩
  have hsum : interior {x : ι → ℝ | ∑ i, x i ≤ 1} = {x | ∑ i, x i < 1} := by
    simpa [S, interior_Iic, preimage] using S.interior_preimage hS (Iic 1)
  have hi (i : ι) : interior {x : ι → ℝ | 0 ≤ x i} = {x | 0 < x i} := by
    simpa [interior_Ici, preimage] using
      ((isOpenMap_eval (X := fun _ : ι => ℝ) i).preimage_interior_eq_interior_preimage
        (continuous_apply i) (Ici 0)).symm
  rw [coordinateSimplex, ofPred_and, ofPred_forall, interior_inter, interior_iInter_of_finite, hsum,
    ofPred_and, ofPred_forall]
  simp_rw [hi]

/-- The coordinate simplex has nonempty interior. -/
theorem nonempty_interior_coordinateSimplex : (interior (coordinateSimplex ι)).Nonempty := by
  rw [interior_coordinateSimplex]
  refine ⟨fun _ => (Fintype.card ι + 1 : ℝ)⁻¹, fun _ => by positivity, ?_⟩
  simp [← div_eq_mul_inv, div_lt_one (by positivity : (0 : ℝ) < Fintype.card ι + 1)]

end TauCeti
