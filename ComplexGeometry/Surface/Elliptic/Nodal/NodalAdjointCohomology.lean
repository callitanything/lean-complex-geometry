module

import ComplexGeometry.Surface.Elliptic.Nodal.NodalResidues
import ComplexGeometry.Curve.Residue.SimpleResidues
import ComplexGeometry.Surface.Normalization.Branch.BranchDifferences
public import ComplexGeometry.AnalyticSet.Smooth.SmoothHypersurface
public import ComplexGeometry.Sheaf.Cohomology.Basic
public import ComplexGeometry.Surface.Elliptic.Nodal.NodalAdjunction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A residue obstruction to vanishing of the first adjoint cohomology
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module holomorphicGerms LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [IsManifold 𝓘(ℂ,E) ∞ X] {i : B → X}
  [FiniteDimensional ℂ E] [T2Space X] {S : Set X} {ι : Type*} {L : LineCocycle E X ι}
  {s : L.sections} (h : IsCurveNormalization E S i) (d : finrank ℂ E = 2)
  (hr : L.IsReducedSection s S) (he : ∀ x, ExtendsEqualValues h.holomorphic x)

namespace IsCurveNormalization

variable [CompactSpace B] [T2Space B]
  (ht : (((canonicalLine E X).tensor L).pullback h.holomorphic).IsTorsion)
  (hz : Subsingleton (moduleCohomology (divisorModule s ((canonicalLine E X).tensor L)) 1))

include d hr he ht hz

theorem sum_nodal_residues_of_subsingleton (T : Finset B)
    (hT : ∀ b, b ∈ T ↔ (h.nodalAdjunction d hr he).val b = 0) (u : B → ℂ) :
    ∑ b ∈ T, u b / sectionDifferential (h.nodalAdjunction d hr he) b 1 = 0 := by
  obtain ⟨t,hv⟩ := h.exists_section_branch_differences d hr _ hz u
  have h₁ := sum_simple_residues ht (fun _ hb ↦ h.nodalAdjunction_simple d hr he hb) t T hT
  have h₂ := h.sum_nodal_residues_of_equal d hr he T hT (t.val - u)
    (fun b c hc ↦ by
      simp only [Pi.sub_apply]
      linear_combination hv b c hc)
  simp only [Pi.sub_apply,sub_div,Finset.sum_sub_distrib,h₁,zero_sub,neg_eq_zero] at h₂
  exact h₂

/-- Vanishing of the first cohomology of the adjoint restriction
excludes nodes if the adjoint pullback to the normalization is torsion. -/
theorem smooth_of_subsingleton_adjoint :
    IsSmoothHypersurface ℂ E S := by
  classical
  refine ⟨h.range_eq ▸ h.proper.isClosedMap.isClosed_range,fun x hx ↦ ?_⟩
  obtain ⟨b,rfl⟩ := h.exists_point hx
  apply (h.nodalAdjunction_ne_zero_iff d hr he b).mp
  intro hb
  let T := (h.finite_nodalAdjunction_zeros d hr he).toFinset
  have hT (c : B) : c ∈ T ↔ (h.nodalAdjunction d hr he).val c = 0 :=
    Set.Finite.mem_toFinset _
  have h₀ := h.sum_nodal_residues_of_subsingleton d hr he ht hz T hT
    (fun c ↦ if b = c then 1 else 0)
  simp only [ite_div,zero_div,Finset.sum_ite_eq,(hT b).mpr hb,↓reduceIte] at h₀
  exact (div_ne_zero one_ne_zero (h.nodalAdjunction_simple d hr he hb)) h₀

end IsCurveNormalization

end ComplexGeometry
