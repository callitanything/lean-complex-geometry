module

public import ComplexGeometry.Fibration.Residue.Trace.OpenResidueForm
public import ComplexGeometry.Fibration.Residue.Trace.Pairing
public import ComplexGeometry.Curve.Trace.OpenDifferentialTrace
public import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalTube
public import ComplexGeometry.Topology.Map.Finite.FiniteTube

/-!
# The residue pairing over open subsets of the base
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
variable (U : Opens B)

/-- Use the finite map on the open tube, with the canonical lines
identified by the differentials of the open inclusions. -/
def residueTraceOn :
    (canonicalLine E M).sectionsOn (fiberTube hp.continuous U) →ₗ[ℂ]
      (L.pullback hj).sectionsOn (fiberTube (hp.comp hj).continuous U) →ₗ[ℂ]
        (canonicalLine ℂ B).sectionsOn U := by
  let r : (canonicalLine E (fiberTube hp.continuous U)).sections →ₗ[ℂ]
      (L.pullback hj).sectionsOn (fiberTube (hp.comp hj).continuous U) →ₗ[ℂ]
        (canonicalLine ℂ U).sections :=
    residueTrace e (contMDiff_tubeProjection hp U)
      (L.toOpen (fiberTube hp.continuous U) s)
      (contMDiff_tubeProjection hj (fiberTube hp.continuous U)) (fun y ↦ hz y.val)
      (injective_mfderiv_tubeProjection hj hdj _)
      (surjective_sectionDifferential_tubeProjection s hj hds _)
      (isClosedMap_tubeProjection_of_finite (hp.comp hj).continuous hcl hf U)
      (finite_fiber_tubeProjection (hp.comp hj).continuous hf U)
  exact
    { toFun := fun η ↦ (canonicalOpenEquiv ℂ U).symm.toLinearMap.comp
        (r (canonicalOpenEquiv E _ η))
      map_add' := by
        intro η ξ
        rw [map_add, map_add, LinearMap.comp_add]
      map_smul' := by
        intro c η
        rw [map_smul, map_smul, RingHom.id_apply]
        apply LinearMap.ext
        intro v
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul] }

theorem residueTraceOn_apply (η : (canonicalLine E M).sectionsOn (fiberTube hp.continuous U))
    (v : (L.pullback hj).sectionsOn (fiberTube (hp.comp hj).continuous U)) :
    residueTraceOn e hp s hj hz hdj hds hcl hf U η v =
      differentialTraceOn (hp.comp hj) hcl hf U (residueFormOn e s hj hz hdj hds
        (fiberTube hp.continuous U) η v) := rfl

theorem residueTraceOn_smul_left (a : HolomorphicFunction ℂ U)
    (η : (canonicalLine E M).sectionsOn (fiberTube hp.continuous U))
    (v : (L.pullback hj).sectionsOn (fiberTube (hp.comp hj).continuous U)) :
    residueTraceOn e hp s hj hz hdj hds hcl hf U
      (holomorphicPullback (contMDiff_tubeProjection hp U) a • η) v =
    a • residueTraceOn e hp s hj hz hdj hds hcl hf U η v := by
  apply (canonicalOpenEquiv ℂ U).injective
  exact residueTrace_smul_left e (contMDiff_tubeProjection hp U)
    (L.toOpen (fiberTube hp.continuous U) s)
    (contMDiff_tubeProjection hj (fiberTube hp.continuous U)) (fun y ↦ hz y.val)
    (injective_mfderiv_tubeProjection hj hdj _)
    (surjective_sectionDifferential_tubeProjection s hj hds _)
    (isClosedMap_tubeProjection_of_finite (hp.comp hj).continuous hcl hf U)
    (finite_fiber_tubeProjection (hp.comp hj).continuous hf U) a
    (canonicalOpenEquiv E _ η) v

theorem residueTraceOn_smul_right (a : HolomorphicFunction ℂ U)
    (η : (canonicalLine E M).sectionsOn (fiberTube hp.continuous U))
    (v : (L.pullback hj).sectionsOn (fiberTube (hp.comp hj).continuous U)) :
    residueTraceOn e hp s hj hz hdj hds hcl hf U η
      (holomorphicPullback (contMDiff_tubeProjection (hp.comp hj) U) a • v) =
    a • residueTraceOn e hp s hj hz hdj hds hcl hf U η v := by
  apply (canonicalOpenEquiv ℂ U).injective
  exact residueTrace_smul_right e (contMDiff_tubeProjection hp U)
    (L.toOpen (fiberTube hp.continuous U) s)
    (contMDiff_tubeProjection hj (fiberTube hp.continuous U)) (fun y ↦ hz y.val)
    (injective_mfderiv_tubeProjection hj hdj _)
    (surjective_sectionDifferential_tubeProjection s hj hds _)
    (isClosedMap_tubeProjection_of_finite (hp.comp hj).continuous hcl hf U)
    (finite_fiber_tubeProjection (hp.comp hj).continuous hf U) a
    (canonicalOpenEquiv E _ η) v

end LineCocycle

end ComplexGeometry
