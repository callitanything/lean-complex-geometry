module

public import ComplexGeometry.Surface.Normalization.TotalDelta
import ComplexGeometry.Curve.Normalization.EulerParametrization
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Divisor.Structure.DivisorEuler
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Euler characteristics of a reduced curve and its normalization
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

section Analytic

variable {E ι : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S : Set X}
  {L : LineCocycle E X ι} {s : L.sections}

theorem LineCocycle.IsReducedSection.isAnalyticHypersurface (hr : L.IsReducedSection s S) :
    IsAnalyticHypersurface E S := by
  intro x
  obtain ⟨ha,hn,hz,_⟩ := hr (L.indexAt x) x (L.mem_domain x)
  exact ⟨_,ha,hn,hz⟩

end Analytic

open Module holomorphicGerms

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {S : Set X} {i : B → X} {x : X} {b : B}

namespace IsCurveNormalization

variable (h : IsCurveNormalization E S i)
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space X] (d : finrank ℂ E = 2)
variable [T2Space B] [CompactSpace X]
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections} (hr : L.IsReducedSection s S)

omit [T2Space B] [CompactSpace X] in
include d in
theorem subsingleton_defect_of_regular (ha : IsAnalyticHypersurface E S)
    (hx : x ∉ S \ hypersurfaceRegularLocus E S) : Subsingleton (h.defect x) := by
  apply (h.subsingleton_defect_iff d x).mpr
  intro he
  exact (ha.slice_iff_mem_regularLocus d he).mpr (of_not_not (fun hn ↦ hx ⟨he,hn⟩))

include d hr h

theorem moduleEulerChar_divisorModule (K : LineCocycle E X κ) :
    moduleEulerChar (divisorModule s K) =
      (K.pullback h.holomorphic).holomorphicEulerChar - h.totalDelta := by
  have ha := hr.isAnalyticHypersurface
  have hr' : L.IsReducedSection s (range i) := h.range_eq.symm ▸ hr
  exact hr'.moduleEulerChar_divisorModule_pullback h.holomorphic K h.proper h.finite
    (ha.finite_singular d) (fun _ hx ↦ h.subsingleton_defect_of_regular d ha hx)

theorem arithmeticGenus_eq :
    arithmeticGenus s = 1 - structureEulerChar ℂ B + h.totalDelta := by
  have ha := hr.isAnalyticHypersurface
  have hr' : L.IsReducedSection s (range i) := h.range_eq.symm ▸ hr
  exact hr'.arithmeticGenus_pullback h.holomorphic h.proper h.finite (ha.finite_singular d)
    (fun _ hx ↦ h.subsingleton_defect_of_regular d ha hx)

end IsCurveNormalization

end ComplexGeometry
