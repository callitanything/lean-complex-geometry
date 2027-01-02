module

public import ComplexGeometry.Surface.Normalization.Branch.BranchJetDivisor
import ComplexGeometry.Curve.LinearSeries.GermInterpolation
import ComplexGeometry.Curve.Normalization.Defect.DirectDefectGerm
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Surface.Normalization.Euler
import ComplexGeometry.Curve.Canonical.CurveCanonicalDegree
import ComplexGeometry.Divisor.Reduced.ReducedRestrictionExact
import ComplexGeometry.Sheaf.Coherent.FiniteCohomology
import ComplexGeometry.Sheaf.Cohomology.Connecting.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.PicardGroup

/-!
# Removing the normalization defect in high degree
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
  (h : IsCurveNormalization E S i) (d : finrank ℂ E = 2)
  (ha : IsAnalyticHypersurface E S)

namespace IsCurveNormalization

open CategoryTheory Limits

variable {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections}
  [ConnectedSpace B] (K : LineCocycle E X κ)

include d ha in
/-- Prescribe the discrepancy of arbitrary branch germs modulo one
ambient germ at each point of the reduced curve. -/
theorem exists_section_mod_fiberPullback_of_degree
    (hd : 2 * (curveGenus B : ℤ) - 2 + CurveDivisor.degree (h.branchJetDivisor d ha) <
      (K.pullback h.holomorphic).degree)
    (u : ∀ x : X, ∀ a : ↥(i ⁻¹' {x}), holomorphicGerms ℂ a.val) :
    ∃ t : (K.pullback h.holomorphic).sections, ∀ x,
      (fun a : ↥(i ⁻¹' {x}) ↦ sectionGerm t a.val - u x a) ∈
        Set.range (fiberPullback h.holomorphic x) := by
  obtain ⟨t,ht⟩ := (K.pullback h.holomorphic).exists_section_mod_parameter_pow
    _ (h.branchJetDivisor_nonneg d ha) hd (fun b ↦ u (i b) ⟨b,rfl⟩)
  refine ⟨t,fun x ↦ h.mem_range_fiberPullback_of_jet d ha x _ ?_⟩
  rintro ⟨b,hb⟩
  change i b = x at hb
  subst x
  exact ht b

theorem surjective_pullbackQuotient_of_degree
    (hd : 2 * (curveGenus B : ℤ) - 2 + CurveDivisor.degree (h.branchJetDivisor d ha) <
      (K.pullback h.holomorphic).degree) :
    Surjective (moduleCohomologyMap 0 (cokernel.π (K.pullbackUnit h.holomorphic))) :=
  K.surjective_pullbackQuotient_of_germs h.holomorphic h.proper.isClosedMap h.finite
    (h.exists_section_mod_fiberPullback_of_degree d ha K hd)

theorem subsingleton_cohomology_one_of_degree (hr : L.IsReducedSection s S)
    (hd : 2 * (curveGenus B : ℤ) - 2 +
      CurveDivisor.degree (h.branchJetDivisor d hr.isAnalyticHypersurface) <
      (K.pullback h.holomorphic).degree) :
    Subsingleton (moduleCohomology (divisorModule s K) 1) := by
  have hr' : L.IsReducedSection s (range i) := h.range_eq.symm ▸ hr
  have he := hr'.shortExact_pullbackSequence h.holomorphic K h.proper.isClosedMap h.finite
  have hz := (LinearMap.surjective_iff_eq_zero_of_exact (moduleCohomologyMap_exact_δ he 0)).mp
    (h.surjective_pullbackQuotient_of_degree d hr.isAnalyticHypersurface K hd)
  have hi := (LinearMap.injective_iff_eq_zero_of_exact (moduleCohomologyδ_exact he 0)).mpr hz
  have hb := CurveDivisor.degree_nonneg
    (h.branchJetDivisor_nonneg d hr.isAnalyticHypersurface)
  have ht := (K.pullback h.holomorphic).subsingleton_cohomology_one_of_degree_gt (by omega)
  have hz' := (finiteDirectImageEquiv h.holomorphic h.proper.isClosedMap h.finite
    (K.pullback h.holomorphic).moduleSheaf 1).surjective.subsingleton
  exact ⟨fun _ _ ↦ hi (hz'.elim _ _)⟩

end IsCurveNormalization

end ComplexGeometry
