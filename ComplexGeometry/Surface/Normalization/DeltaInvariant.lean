module

public import ComplexGeometry.Curve.Normalization.LocalDefect
import ComplexGeometry.Surface.Resolution.SingularCurvePoints
import ComplexGeometry.Fibration.DirectImage.RankOne.IsolatedFiberQuotient
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
import ComplexGeometry.Surface.Normalization.Local.PuncturedSupport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The delta invariant is finite and detects the singular locus
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module holomorphicGerms LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {S : Set X} {i : B → X} {x : X} {b : B}

namespace IsCurveNormalization

variable (h : IsCurveNormalization E S i)
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space X] (d : finrank ℂ E = 2)
variable [T2Space B] (ha : IsAnalyticHypersurface E S)

include d ha

theorem finiteDimensional_defect (x : X) : FiniteDimensional ℂ (h.defect x) := by
  apply finiteDimensional_fiberQuotient_of_isolated h.holomorphic h.proper (h.finite x)
  filter_upwards [ha.eventually_slice_surface d x] with y hy
  exact h.unique_immersion hy

theorem delta_eq_zero_iff (x : X) :
    h.delta x = 0 ↔ (x ∈ S → IsHolomorphicSliceAt ℂ ℂ E S x) := by
  have := h.finiteDimensional_defect d ha x
  exact finrank_zero_iff.trans (h.subsingleton_defect_iff d x)

theorem delta_pos_iff (x : X) :
    0 < h.delta x ↔ x ∈ S \ hypersurfaceRegularLocus E S := by
  rw [Nat.pos_iff_ne_zero,Ne,h.delta_eq_zero_iff d ha,not_imp]
  exact and_congr_right fun hx ↦ (ha.slice_iff_mem_regularLocus d hx).not

theorem support_delta : Function.support h.delta = S \ hypersurfaceRegularLocus E S := by
  ext x
  exact Nat.pos_iff_ne_zero.symm.trans (h.delta_pos_iff d ha x)

theorem finite_support_delta [CompactSpace X] : Function.HasFiniteSupport h.delta := by
  change (Function.support h.delta).Finite
  rw [h.support_delta d ha]
  exact ha.finite_singular d

theorem card_fiber_le (x : X) : Nat.card ↥(i ⁻¹' {x}) ≤ h.delta x + 1 := by
  have := h.finiteDimensional_defect d ha x
  exact h.card_le_delta_add_one

end IsCurveNormalization

end ComplexGeometry
