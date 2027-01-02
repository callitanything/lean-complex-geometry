module

public import ComplexGeometry.Fibration.Residue.Trace.OpenResidueTrace
import ComplexGeometry.Fibration.Residue.Trace.ResidueTraceLift
import ComplexGeometry.Topology.FiberBundle.Restriction.TubeProper
public import ComplexGeometry.LineBundle.Pullback.PullbackOpen
import ComplexGeometry.Curve.Trace.TraceRestriction

/-!
# Restriction and vanishing for the residue trace
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  (e : E ≃ₗ[ℂ] ℂ × ℂ)
variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
variable {ι : Type*} {L : LineCocycle E M ι} (s : L.sections)
variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  {j : D → M} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hz : ∀ y, s.val (j y) = 0)
  (hdj : ∀ y, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  (hds : ∀ y, Surjective (sectionDifferential s (j y)))

variable [T2Space D] (hcl : IsClosedMap (p ∘ j)) (hf : ∀ t, ((p ∘ j) ⁻¹' {t}).Finite)

theorem residueTraceOn_restrict {U V : Opens B} (h : U ≤ V)
    (η : (canonicalLine E M).sectionsOn (fiberTube hp.continuous V))
    (v : (L.pullback hj).sectionsOn (fiberTube (hp.comp hj).continuous V)) :
    residueTraceOn e hp s hj hz hdj hds hcl hf U
      ((canonicalLine E M).restrictSections (show fiberTube hp.continuous U ≤
        fiberTube hp.continuous V from fun _ hx ↦ h hx) η)
      ((L.pullback hj).restrictSections (show fiberTube (hp.comp hj).continuous U ≤
        fiberTube (hp.comp hj).continuous V from fun _ hy ↦ h hy) v) =
    (canonicalLine ℂ B).restrictSections h (residueTraceOn e hp s hj hz hdj hds hcl hf V η v) := by
  rw [residueTraceOn_apply, residueTraceOn_apply]
  erw [← differentialTraceOn_restrict (hp.comp hj) hcl hf h]
  apply congrArg
  exact residueFormOn_restrict e s hj hz hdj hds (show fiberTube hp.continuous U ≤
    fiberTube hp.continuous V from fun _ hx ↦ h hx) η v

theorem residueTraceOn_toOpen (U : Opens B) (η : (canonicalLine E M).sections)
    (v : (L.pullback hj).sections) :
    residueTraceOn e hp s hj hz hdj hds hcl hf U
      ((canonicalLine E M).toOpen (fiberTube hp.continuous U) η)
      ((L.pullback hj).toOpen (fiberTube (hp.comp hj).continuous U) v) =
    (canonicalLine ℂ B).toOpen U (residueTrace e hp s hj hz hdj hds hcl hf η v) := by
  rw [residueTraceOn_apply, residueTrace_apply, ← differentialTraceOn_toOpen]
  apply congrArg
  exact residueFormOn_toOpen e s hj hz hdj hds _ η v

variable [T2Space M] (hpr : IsProperMap p) (hjj : Injective j) (hs : ∀ x, s.val x = 0 → x ∈ range j)

include hpr hjj hs in
theorem residueTraceOn_pullback (U : Opens B)
    (η : (canonicalLine E M).sectionsOn (fiberTube hp.continuous U))
    (u : L.sectionsOn (fiberTube hp.continuous U)) :
    residueTraceOn e hp s hj hz hdj hds hcl hf U η
      (L.pullbackOn hj (fiberTube hp.continuous U) u) = 0 := by
  apply (canonicalOpenEquiv ℂ U).injective
  rw [map_zero]
  exact residueTrace_pullback e (contMDiff_tubeProjection hp U)
    (L.toOpen (fiberTube hp.continuous U) s)
    (contMDiff_tubeProjection hj (fiberTube hp.continuous U)) (fun y ↦ hz y.val)
    (injective_mfderiv_tubeProjection hj hdj _)
    (surjective_sectionDifferential_tubeProjection s hj hds _)
    (isClosedMap_tubeProjection_of_finite (hp.comp hj).continuous hcl hf U)
    (finite_fiber_tubeProjection (hp.comp hj).continuous hf U)
    (isProperMap_tubeProjection hp.continuous hpr U)
    (injective_tubeProjection_of_injective hj hjj _)
    (mem_range_tubeProjection_of_section s hj hs _) (canonicalOpenEquiv E _ η) u

end LineCocycle

end ComplexGeometry
