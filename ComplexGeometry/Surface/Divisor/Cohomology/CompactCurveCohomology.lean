module

import ComplexGeometry.Sheaf.Coherent.CompactCohomologyBounds
public import ComplexGeometry.Curve.Normalization.Basic
public import ComplexGeometry.Curve.Normalization.Defect.FiberQuotient
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Sheaf.Cohomology.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Curve.Degree.CurveEulerChar
import ComplexGeometry.Divisor.Reduced.ReducedRestrictionExact
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Sheaf.Coherent.FiniteCohomology
import ComplexGeometry.Sheaf.Cohomology.CohomologySegments
import ComplexGeometry.Surface.Normalization.DeltaInvariant
import ComplexGeometry.Surface.Normalization.Euler
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.PicardGroup

/-!
# Cohomology of the restriction of a line to a compact reduced curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle holomorphicGerms

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {S : Set X} {i : B → X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B]
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections}
  (h : IsCurveNormalization E S i) (d : finrank ℂ E = 2)
  (hr : L.IsReducedSection s S) (K : LineCocycle E X κ)

namespace IsCurveNormalization

omit [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] in
include h d in
theorem finite_singular_of_compact_source (ha : IsAnalyticHypersurface E S) :
    (S \ hypersurfaceRegularLocus E S).Finite := by
  have hk : IsCompact S := h.range_eq ▸ isCompact_range h.holomorphic.continuous
  exact (ha.finite_singularOn d hk).subset fun _ hx ↦ ⟨hx.1,hx⟩

include d in
theorem cohomology_pullbackQuotient (ha : IsAnalyticHypersurface E S) (q : ℕ) :
    FiniteDimensional ℂ (moduleCohomology (K.pullbackQuotient h.holomorphic) q) ∧
      (1 ≤ q → Subsingleton (moduleCohomology (K.pullbackQuotient h.holomorphic) q)) := by
  let e := fun x ↦ K.pullbackQuotientStalkEquiv h.holomorphic h.proper.isClosedMap (h.finite x)
  apply cohomology_of_finite_stalk_support (h.finite_singular_of_compact_source d ha)
  · exact fun x hx ↦ (e x).toEquiv.subsingleton_congr.mpr
      (h.subsingleton_defect_of_regular d ha hx)
  · intro x _
    let := h.finiteDimensional_defect d ha x
    exact FiniteDimensional.of_injective _ (e x).injective

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] in
theorem cohomology_of_compact_source (q : ℕ) :
    FiniteDimensional ℂ (moduleCohomology
      ((holomorphicPushforward h.holomorphic).obj (K.pullback h.holomorphic).moduleSheaf) q) ∧
      (2 ≤ q → Subsingleton (moduleCohomology
        ((holomorphicPushforward h.holomorphic).obj (K.pullback h.holomorphic).moduleSheaf) q)) := by
  let A := K.pullback h.holomorphic
  let e := finiteDirectImageEquiv h.holomorphic h.proper.isClosedMap h.finite A.moduleSheaf q
  let := A.finiteDimensional_cohomology q
  exact ⟨FiniteDimensional.of_injective _ e.symm.injective,fun hq ↦
    e.toEquiv.subsingleton_congr.mp (A.subsingleton_cohomology_curve q hq)⟩

include d hr h in
theorem cohomology_divisorModule (q : ℕ) :
    FiniteDimensional ℂ (moduleCohomology (divisorModule s K) q) ∧
      (2 ≤ q → Subsingleton (moduleCohomology (divisorModule s K) q)) := by
  have hr' : L.IsReducedSection s (range i) := h.range_eq.symm ▸ hr
  exact cohomology_left_of_shortExact
    (hr'.shortExact_pullbackSequence h.holomorphic K h.proper.isClosedMap h.finite)
    (h.cohomology_of_compact_source K)
    (h.cohomology_pullbackQuotient d K hr.isAnalyticHypersurface) q

end IsCurveNormalization

end ComplexGeometry
