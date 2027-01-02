module

import ComplexGeometry.Topology.Cohomology.Rational.RationalKernel
import ComplexGeometry.AnalyticSet.Meridian.Kernel.Filling
public import ComplexGeometry.AnalyticSet.Meridian.Kernel.MeridianClasses
public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap

/-!
# First homology of the complement of an analytic subset over the rationals

The kernel of inclusion is spanned by meridians of chart lines, or
equivalently by all filling disks. These assertions require no choice
of irreducible components or smoothness of the removed subset.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace IsAnalyticComplement

variable {M : Type} [TopologicalSpace M]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [ChartedSpace E M]
  [PreconnectedSpace M] {V : Opens M}
  (h : IsAnalyticComplement E F V) (hn : (V : Set M).Nonempty)

include h hn

theorem surjective_rationalHomology_map_one :
    Surjective (RationalHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M)) 1) := by
  apply RationalHomology.surjective_map
  exact h.surjective_firstHomology_map hn

variable [IsManifold 𝓘(ℂ, E) ∞ M]

theorem ker_rationalHomology_map_eq_span_chartMeridians :
    LinearMap.ker (RationalHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M)) 1) =
      Submodule.span ℚ (IntegralHomology.toRational V 1 '' chartMeridians E V) := by
  apply RationalHomology.ker_map_eq_span
  exact h.ker_firstHomology_map_eq_closure_chartMeridians hn

theorem ker_rationalHomology_map_eq_span_fillingMeridians :
    LinearMap.ker (RationalHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M)) 1) =
      Submodule.span ℚ (IntegralHomology.toRational V 1 '' fillingMeridians E V) := by
  apply RationalHomology.ker_map_eq_span
  exact h.ker_firstHomology_map_eq_closure_fillingMeridians hn

theorem span_chartMeridians_eq_top (hb : firstBettiNumber M = 0) :
    Submodule.span ℚ (IntegralHomology.toRational V 1 '' chartMeridians E V) = ⊤ := by
  apply RationalHomology.span_eq_top_of_bettiNumber_eq_zero
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M)) 1 hb
  exact h.ker_firstHomology_map_eq_closure_chartMeridians hn

theorem span_fillingMeridians_eq_top (hb : firstBettiNumber M = 0) :
    Submodule.span ℚ (IntegralHomology.toRational V 1 '' fillingMeridians E V) = ⊤ := by
  apply RationalHomology.span_eq_top_of_bettiNumber_eq_zero
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M)) 1 hb
  exact h.ker_firstHomology_map_eq_closure_fillingMeridians hn

end IsAnalyticComplement

end ComplexGeometry
