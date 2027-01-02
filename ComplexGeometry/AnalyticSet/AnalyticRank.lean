module

import ComplexGeometry.AnalyticSet.AnalyticOperations
public import ComplexGeometry.Manifold.Chart.ChartDifferential
import ComplexGeometry.Algebra.LinearMap.Minors
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import ComplexGeometry.AnalyticSet.Basic

/-!
# Analyticity of the rank loci of a holomorphic map

The minors are computed in fixed charts. The dimension of the range is
independent of the tangent frames used in the manifold differential.
-/

public section

open Module Function Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

variable {E M F N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) ∞ N] {f : M → N}

theorem finrank_range_chartDifferential {p x : M}
    (hx : x ∈ (chartAt E p).source) (hy : f x ∈ (chartAt F (f p)).source) :
    finrank ℂ (chartDifferential E F f p x).range =
      finrank ℂ (modelDifferential E F f x).range := by
  change finrank ℂ ((preferredToChart hy).toLinearMap.comp
    ((modelDifferential E F f x).comp (preferredToChart hx).symm.toLinearMap)).range = _
  rw [LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
      (preferredToChart hx).symm.surjective), LinearEquiv.finrank_map_eq]

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

theorem isAnalyticSubset_rank_lt (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f) (k : ℕ) :
    IsAnalyticSubset E {x | finrank ℂ (modelDifferential E F f x).range < k} := by
  let b := finBasis ℂ E
  let c := finBasis ℂ F
  apply isAnalyticSubset_of_local_equations
    (ι := (Fin k → Fin (finrank ℂ F)) × (Fin k → Fin (finrank ℂ E)))
  intro p
  let A := fun x ↦ LinearMap.toMatrix b c (chartDifferential E F f p x)
  refine ⟨fun ij x ↦ ((A x).submatrix ij.1 ij.2).det,fun ij ↦ ?_,?_⟩
  · simp only [Matrix.det_apply']
    apply ContMDiffAt.sum
    intro σ _
    apply ContMDiffAt.mul contMDiffAt_const
    apply ContMDiffAt.prod
    intro i _
    simp only [Matrix.submatrix_apply, A, LinearMap.toMatrix_apply]
    exact ((c.coord (ij.1 (σ i))).toContinuousLinearMap.contMDiff _).comp p
      (contMDiffAt_chartDifferential (hf p) (b (ij.2 i)))
  have hx := (chartAt E p).open_source.mem_nhds (mem_chart_source E p)
  have hy := (chartAt F (f p)).open_source.mem_nhds (mem_chart_source F (f p))
  filter_upwards [hx,(hf p).continuousAt.preimage_mem_nhds hy] with x h₁ h₂
  simp only [Prod.forall, ← rank_lt_iff_minors_zero,
    (A x).rank_eq_finrank_range_toLin c b]
  rw [show Matrix.toLin b c (A x) = _ from Matrix.toLin_toMatrix b c _,
    finrank_range_chartDifferential (f := f) h₁ h₂]

theorem isAnalyticSubset_criticalPoints (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f) :
    IsAnalyticSubset E {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)} := by
  convert isAnalyticSubset_rank_lt hf (finrank ℂ F) using 1
  ext x
  change (¬ Surjective (modelDifferential E F f x)) ↔ _
  rw [← LinearMap.range_eq_top, Submodule.eq_top_iff_finrank_eq, mem_ofPred_eq]
  exact (lt_iff_le_and_ne.trans (and_iff_right (Submodule.finrank_le _))).symm

end ComplexGeometry
