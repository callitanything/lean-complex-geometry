module

import ComplexGeometry.Surface.Resolution.ResolutionCurve
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Curve.Normalization.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Normalizations in the presence of finitely many singularities
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {x : X} {S : Set X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] {f g : X → ℂ}

variable [T2Space X] (ha : IsAnalyticHypersurface E S) (d : finrank ℂ E = 2)

include d ha

theorem IsAnalyticHypersurface.exists_normalization_of_finite
    (hf : {y ∈ S | ¬ IsHolomorphicSliceAt ℂ ℂ E S y}.Finite) :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B)
      (_ : IsManifold 𝓘(ℂ) ∞ B) (_ : T2Space B) (i : B → X),
      IsCurveNormalization E S i := by
  obtain ⟨L,s,hr⟩ := ha.exists_reduced_section
  have he : {y | s.val y = 0} = S := Set.ext (fun y ↦ hr.eq_zero_iff y)
  subst S
  have h' : {y | ¬HasSmoothSupportAt s y}.Finite := by
    apply hf.subset
    intro y hy
    exact not_imp.mp (show ¬ (s.val y = 0 → _) from hy)
  obtain ⟨R⟩ := nonempty_curveResolution_of_finite d hr.dense_nonzero h'
  exact ⟨R.Curve,R.curveTopology,R.curveCharts,R.curveManifold,R.curveHausdorff,
    R.normalization,R.isCurveNormalization⟩

theorem IsAnalyticHypersurface.exists_compact_normalization [CompactSpace X] :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B)
      (_ : IsManifold 𝓘(ℂ) ∞ B) (_ : T2Space B) (_ : CompactSpace B)
      (i : B → X), IsCurveNormalization E S i := by
  obtain ⟨L,s,hr⟩ := ha.exists_reduced_section
  have he : {y | s.val y = 0} = S := Set.ext (fun y ↦ hr.eq_zero_iff y)
  subst S
  obtain ⟨R⟩ := nonempty_curveResolution d hr.dense_nonzero
  exact ⟨R.Curve,R.curveTopology,R.curveCharts,R.curveManifold,R.curveHausdorff,
    R.curveCompact,R.normalization,R.isCurveNormalization⟩

end ComplexGeometry
