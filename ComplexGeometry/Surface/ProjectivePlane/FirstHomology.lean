module

import ComplexGeometry.Surface.ProjectivePlane.Atlas
import ComplexGeometry.Surface.ProjectivePlane.Compact
import ComplexGeometry.Topology.Homology.DegreeOne.HomologyStructure
import ComplexGeometry.AnalyticSet.AnalyticLoci
import ComplexGeometry.AnalyticSet.AnalyticSubsetTrace
public import Mathlib.Analysis.Convex.Contractible
public import ComplexGeometry.AnalyticSet.Basic
public import ComplexGeometry.Surface.ProjectivePlane.Charts
public import ComplexGeometry.Topology.Betti.Basic

/-!
# The first homology of the projective plane
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.ProjectivePlane

theorem isAnalyticSubset_hyperplane (i : Fin 3) :
    IsAnalyticSubset (ℂ × ℂ) (patch i)ᶜ := by
  apply isAnalyticSubset_of_local_zero (F := ℂ) (isOpen_patch i).isClosed_compl
  intro p _
  obtain ⟨j,hj⟩ := exists_mem_patch p
  refine ⟨fun q ↦ normalized j (affine j q) i,?_,?_⟩
  · have h : ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (fun z ↦ normalized j z i) (affine j p) :=
      contMDiffAt_iff_contDiffAt.mpr (contDiff_normalized_apply j i).contDiffAt
    exact h.comp p (isLocalDiffeomorphAt_affine j hj).contMDiffAt
  filter_upwards [(isOpen_patch j).mem_nhds hj] with q hq
  have hq' := mem_patch_mk i (normalized j (affine j q)) (normalized_ne_zero j _)
  rw [← affine_symm,(affine j).left_inv hq] at hq'
  exact (not_congr hq').trans not_not

/-- The inclusion of an affine patch surjects on first homology. -/
theorem subsingleton_firstHomology : Subsingleton (FirstHomology ProjectivePlane) := by
  let U : Opens ProjectivePlane := ⟨patch 0,isOpen_patch 0⟩
  have ht : ContractibleSpace (affine 0).target := by
    rw [affine_target]
    exact (convex_univ (𝕜 := ℝ) (E := ℂ × ℂ)).contractibleSpace univ_nonempty
  let : ContractibleSpace U := (affine 0).toHomeomorphSourceTarget.contractibleSpace_iff.mpr ht
  let := subsingleton_firstHomology_of_simplyConnected U
  have ha : IsAnalyticSubset (ℂ × ℂ) (U : Set ProjectivePlane)ᶜ := isAnalyticSubset_hyperplane 0
  exact (ha.surjective_firstHomology_map (Set.nonempty_coe_sort.mp inferInstance)).subsingleton

theorem firstBettiNumber_eq_zero : firstBettiNumber ProjectivePlane = 0 := by
  let := subsingleton_firstHomology
  exact bettiNumber_eq_zero_of_subsingleton _ 1

end ComplexGeometry.ProjectivePlane
