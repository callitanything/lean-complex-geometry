module

import ComplexGeometry.Surface.Divisor.Cohomology.CompactCurveCohomology
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Surface.Normalization.TotalDelta
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Curve.Degree.CurveEulerChar
import ComplexGeometry.Curve.Normalization.EulerParametrization
import ComplexGeometry.Divisor.Reduced.ReducedRestrictionExact
import ComplexGeometry.Sheaf.Coherent.CompactCohomologyBounds
import ComplexGeometry.Sheaf.Support.FiniteSupport
import ComplexGeometry.Surface.Normalization.Euler
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.PicardGroup

/-!
# The Euler characteristic of a reduced curve with compact normalization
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

include d hr h in
theorem moduleEulerChar_divisorModule_of_compact_source :
    moduleEulerChar (divisorModule s K) =
      (K.pullback h.holomorphic).holomorphicEulerChar - h.totalDelta := by
  have ha := hr.isAnalyticHypersurface
  have hr' : L.IsReducedSection s (range i) := h.range_eq.symm ▸ hr
  have hc := h.cohomology_pullbackQuotient d K ha
  have he := moduleEulerChar_add_of_cohomology_bounds
    (hr'.shortExact_pullbackSequence h.holomorphic K h.proper.isClosedMap h.finite)
    (h.cohomology_divisorModule d hr K)
    (fun q ↦ ⟨(hc q).1,fun hq ↦ (hc q).2 (by omega)⟩)
  change moduleEulerChar ((holomorphicPushforward h.holomorphic).obj
    (K.pullback h.holomorphic).moduleSheaf) =
      moduleEulerChar (divisorModule s K) + moduleEulerChar (K.pullbackQuotient h.holomorphic) at he
  have hv : moduleEulerChar (K.pullbackQuotient h.holomorphic) = h.totalDelta := by
    let := (hc 0).1
    let e := fun x ↦ K.pullbackQuotientStalkEquiv h.holomorphic h.proper.isClosedMap (h.finite x)
    have hz : ∀ x ∉ S \ hypersurfaceRegularLocus E S,
        Subsingleton (moduleStalk (K.pullbackQuotient h.holomorphic) x) :=
      fun x hx ↦ (e x).toEquiv.subsingleton_congr.mpr (h.subsingleton_defect_of_regular d ha hx)
    rw [moduleEulerChar_eq_sum_stalk (h.finite_singular_of_compact_source d ha) hz]
    unfold totalDelta
    congr 1
    funext x
    rw [(e x).finrank_eq]
    rfl
  rw [← moduleEulerChar_eq_of_finite h.holomorphic h.proper.isClosedMap h.finite,hv] at he
  exact eq_sub_of_add_eq he.symm

include d hr h in
theorem arithmeticGenus_of_compact_source [ConnectedSpace B] :
    arithmeticGenus s = (curveGenus B : ℤ) + h.totalDelta := by
  rw [arithmeticGenus,divisorStructureModule,
    h.moduleEulerChar_divisorModule_of_compact_source d hr]
  change 1 - (structureEulerChar ℂ B - h.totalDelta) = _
  rw [structureEulerChar_curve]
  ring

end IsCurveNormalization

end ComplexGeometry
