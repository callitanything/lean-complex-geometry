/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/ContMDiffMap/Chart/Differential.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.WithSeminorms
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Joint continuity of coordinate differentials

The first coordinate derivative varies continuously with the map and the chart point in the
weak Whitney topology. The derivative is taken within the extended chart target, including
boundary and corner points. This is the operator-valued form of joint chart-jet evaluation,
used when inverting the differential of a diffeomorphism. The proof specializes
`ContMDiffMap.tendsto_iteratedFDerivWithin_extChartAt` to order one and uses Mathlib's
`continuousMultilinearCurryFin1` to obtain a continuous linear operator.

First coordinate derivatives, as linear operators, and second coordinate derivatives, as bilinear
operators, converge uniformly on compact subsets of the chart target
(`TauCeti.tendstoUniformlyOn_fderivWithin_extChartAt`,
`TauCeti.tendstoUniformlyOn_fderivWithin_fderivWithin_extChartAt`). This is the form of `C²`
closeness used for the persistence of nondegenerate critical points. Quantitatively, on a compact
subset `K` of the chart target, the first and second coordinate derivatives of two vector-valued
maps differ at most by the compact chart derivative seminorms of order one and two on `K` of their
difference (`ContMDiffMap.norm_fderivWithin_sub_le_chartDerivativeSeminorm`,
`ContMDiffMap.norm_fderivWithin_fderivWithin_sub_le_chartDerivativeSeminorm`), so a ball for the
compact chart `C²` seminorm of `K`, as in the neighbourhoods of the strong Whitney topology,
controls both on `K`.

For `1 ≤ n` and a point `x` of `M`, taking the derivative at `x` of vector-valued `C^n` maps is
therefore a continuous linear map `h ↦ dh_x : C^n(M, F) →L T_x M →L F` for the weak Whitney
topology (`ContMDiffMap.mvfderivCLM`). This holds on manifolds with boundary or corners and in any
regularity `n ≥ 1`, including the finite orders `C^k` on which the Banach space structure of a
compact manifold lives.
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [LocallyCompactSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]

end TauCeti

namespace ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ∞ω} [IsManifold I n M]

/-- On a compact coordinate set `K`, the first coordinate derivatives of two `C^n` maps differ at
most by the first-order derivative seminorm on `K` of their difference. -/
theorem norm_fderivWithin_sub_le_chartDerivativeSeminorm {x : M}
    (K : TopologicalSpace.Compacts (extChartAt I x).target) (hn : ((1 : ℕ) : ℕ∞ω) ≤ n)
    (f g : C^n⟮I, M; 𝓘(𝕜, F), F⟯) {z : (extChartAt I x).target} (hz : z ∈ K) :
    ‖fderivWithin 𝕜 (g ∘ (extChartAt I x).symm) (extChartAt I x).target z -
        fderivWithin 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x).target z‖ ≤
      chartDerivativeSeminorm x K 1 hn (g - f) := by
  have hK := (chartDerivativeSeminorm_le_iff x K 1 hn (g - f) (apply_nonneg _ _)).1 le_rfl z hz
  rw [chartIteratedFDeriv_sub, sub_apply, chartIteratedFDeriv_self_target_apply,
    chartIteratedFDeriv_self_target_apply] at hK
  have hu := uniqueDiffOn_extChartAt_target (I := I) x z z.property
  refine ContinuousLinearMap.opNorm_le_bound _ (apply_nonneg _ _) fun v ↦ ?_
  calc _ = ‖(iteratedFDerivWithin 𝕜 1 (g ∘ (extChartAt I x).symm) (extChartAt I x).target z -
          iteratedFDerivWithin 𝕜 1 (f ∘ (extChartAt I x).symm) (extChartAt I x).target z)
            ![v]‖ := by
        simp only [sub_apply, iteratedFDerivWithin_one_apply hu, Matrix.cons_val_fin_one]
    _ ≤ _ * ∏ i, ‖(![v] : Fin 1 → E) i‖ := ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hK (norm_nonneg v)

/-- On a compact coordinate set `K`, the second coordinate derivatives of two `C^n` maps differ at
most by the second-order derivative seminorm on `K` of their difference. -/
theorem norm_fderivWithin_fderivWithin_sub_le_chartDerivativeSeminorm {x : M}
    (K : TopologicalSpace.Compacts (extChartAt I x).target) (hn : ((2 : ℕ) : ℕ∞ω) ≤ n)
    (f g : C^n⟮I, M; 𝓘(𝕜, F), F⟯) {z : (extChartAt I x).target} (hz : z ∈ K) :
    ‖fderivWithin 𝕜 (fderivWithin 𝕜 (g ∘ (extChartAt I x).symm) (extChartAt I x).target)
          (extChartAt I x).target z -
        fderivWithin 𝕜 (fderivWithin 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x).target)
          (extChartAt I x).target z‖ ≤
      chartDerivativeSeminorm x K 2 hn (g - f) := by
  have hK := (chartDerivativeSeminorm_le_iff x K 2 hn (g - f) (apply_nonneg _ _)).1 le_rfl z hz
  rw [chartIteratedFDeriv_sub, sub_apply, chartIteratedFDeriv_self_target_apply,
    chartIteratedFDeriv_self_target_apply] at hK
  have hu := uniqueDiffOn_extChartAt_target (I := I) x
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (apply_nonneg _ _) fun v w ↦ ?_
  calc _ = ‖(iteratedFDerivWithin 𝕜 2 (g ∘ (extChartAt I x).symm) (extChartAt I x).target z -
          iteratedFDerivWithin 𝕜 2 (f ∘ (extChartAt I x).symm) (extChartAt I x).target z)
            ![v, w]‖ := by
        simp only [sub_apply, iteratedFDerivWithin_two_apply' _ hu z.property]
    _ ≤ _ * ∏ i, ‖(![v, w] : Fin 2 → E) i‖ := ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ _ := by
        simpa [mul_assoc] using
          mul_le_mul_of_nonneg_right hK (mul_nonneg (norm_nonneg v) (norm_nonneg w))

end ContMDiffMap
