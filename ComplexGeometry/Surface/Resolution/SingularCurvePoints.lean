module

import ComplexGeometry.Divisor.Reduced.ReducedMultiplicity
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Manifold.Immersion.ImmersionSlice
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.LineBundle.Section.FiniteMultiplicity
import ComplexGeometry.Surface.Resolution.SingularSupport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The nonsmooth points of a reduced curve on a complex surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] {S : Set X} {x : X}
  (d : finrank ℂ E = 2) (ha : IsAnalyticHypersurface E S)

namespace IsAnalyticHypersurface

include d ha

theorem slice_iff_mem_regularLocus (hx : x ∈ S) :
    IsHolomorphicSliceAt ℂ ℂ E S x ↔ x ∈ hypersurfaceRegularLocus E S := by
  obtain ⟨L,s,hr⟩ := ha.exists_reduced_section
  have he : {y | s.val y = 0} = S := Set.ext (fun y ↦ hr.eq_zero_iff y)
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,d])
  refine ⟨fun hs ↦ hs.mem_hypersurfaceRegularLocus e hx,fun h ↦ ?_⟩
  have hm := hr.multiplicityAt_eq_one_iff_mem.mpr h
  rw [← he] at hx ⊢
  exact hasSmoothSupportAt_of_multiplicityAt_eq_one e hm hx

variable [T2Space X]

theorem finite_singularOn {K : Set X} (hk : IsCompact K) :
    (K ∩ (S \ hypersurfaceRegularLocus E S)).Finite := by
  obtain ⟨L,s,hr⟩ := ha.exists_reduced_section
  let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [d,finrank_prod])
  apply (finite_nonsmoothSupport_on (s := s) e hk
    (fun y _ ↦ multiplicityAt_ne_top_of_dense hr.dense_nonzero y)).subset
  intro y hy
  refine ⟨hy.1,fun hs ↦ hy.2.2 ?_⟩
  exact hr.multiplicityAt_eq_one_iff_mem.mp
    ((hr.multiplicityAt_eq_one_iff_smooth e.toLinearEquiv ((hr.eq_zero_iff y).mpr hy.2.1)).mpr hs)

theorem finite_singular [CompactSpace X] :
    (S \ hypersurfaceRegularLocus E S).Finite := by
  simpa using ha.finite_singularOn d isCompact_univ

end IsAnalyticHypersurface

end ComplexGeometry
