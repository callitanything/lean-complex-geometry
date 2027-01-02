module

import ComplexGeometry.Surface.Normalization.Branch.BranchTransport
import ComplexGeometry.Surface.Normalization.Local.ReducedBranches
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Surface.Normalization.Branch.BranchSum
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Intersection multiplicities computed on any normalization
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle Module
universe u

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] {ι : Type u}
  {L : LineCocycle E X ι} {s : L.sections}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] in
theorem LineCocycle.isAnalyticHypersurface_of_dense_nonzero
    (hd : Dense {x | s.val x ≠ 0}) :
    IsAnalyticHypersurface E {x | s.val x = 0} := by
  intro x
  have hu := (L.domain _).isOpen.mem_nhds (L.mem_domain x)
  refine ⟨_,L.mem_sections_iff_at_index.mp s.property x,?_,?_⟩
  · exact ((mem_closure_iff_frequently.mp (hd x)).and_eventually hu).mono
      fun y hy ↦ (L.coeff_eq_zero_iff s.val hy.2).not.mpr hy.1
  filter_upwards [hu] with y hy
  exact (L.coeff_eq_zero_iff s.val hy).symm

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] {i : B → X} {Z : Set X}

namespace CurveResolution

variable (R : CurveResolution s)

theorem existsUnique_equiv (h : IsCurveNormalization E {x | s.val x = 0} i) :
    ∃! e : B ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ R.Curve, R.normalization ∘ e = i :=
  R.isCurveNormalization.existsUnique_equiv_of_analytic h
    (isAnalyticHypersurface_of_dense_nonzero R.dense) R.dimension

end CurveResolution

namespace IsCurveNormalization

theorem localIntersection_eq_sum_branchOrder [CompactSpace X]
    (h : IsCurveNormalization E Z i) (d : finrank ℂ E = 2) (hr : L.IsReducedSection s Z)
    {κ : Type*} {K : LineCocycle E X κ} {t : K.sections} (hf : (commonZeros s t).Finite)
    (x : X) :
    localIntersection s t x =
      ∑ b ∈ (h.finite x).toFinset, (h.branchOrder t b).toNat := by
  have he : {y | s.val y = 0} = Z := Set.ext (fun y ↦ hr.eq_zero_iff y)
  subst Z
  obtain ⟨R⟩ := nonempty_curveResolution d hr.dense_nonzero
  obtain ⟨e,he,_⟩ := R.existsUnique_equiv h
  exact (R.localIntersection_eq_sum_branchOrder hr hf x).trans
    (R.isCurveNormalization.sum_branchOrder_equiv h he t x)

end IsCurveNormalization

end ComplexGeometry
