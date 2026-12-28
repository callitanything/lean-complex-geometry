module

public import ComplexGeometry.Topology.Cohomology.Rational.NonconstantPullback
public import ComplexGeometry.Topology.FibreBundle.Restriction.TubeCohomology
public import ComplexGeometry.Fibration.RegularFibre.Basic
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
public import ComplexGeometry.Fibration.Curve.CurveSurjection

/-!
# Surjections to curves on compact regular fibres
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)
  {U : Opens B}
  (d : E ≃ₗ[ℂ] F × ℂ)
  {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ∞ Y]
  [T2Space Y] [PreconnectedSpace Y]
  (f : C(↥(fibreTube hp.continuous U), Y)) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f)
  (hy : 0 < Module.finrank ℚ (RationalCohomology Y 1))

include hpr hs d hf hy

omit [T2Space B] [T2Space M] in
theorem surjective_regularFibre_of_injective_rationalPullback (a : U)
    (ha : ∀ x, p x = a.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (hc : IsPreconnected (p ⁻¹' {a.val}))
    (hi : Injective (RationalCohomology.pullback
      (f.comp (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a)) 1)) :
    Surjective (f.comp (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a)) := by
  let A := regularFibreAtlas d hp a.val ha
  let : ChartedSpace F ↥(p ⁻¹' {a.val}) := A.chartedSpace
  let : IsManifold 𝓘(ℂ, F) ∞ ↥(p ⁻¹' {a.val}) := A.isManifold
  let : CompactSpace ↥(p ⁻¹' {a.val}) :=
    isCompact_iff_compactSpace.mp (hpr.isCompact_preimage isCompact_singleton)
  let : PreconnectedSpace ↥(p ⁻¹' {a.val}) := Subtype.preconnectedSpace hc
  obtain ⟨x, hx⟩ := hs a.val
  let : Nonempty ↥(p ⁻¹' {a.val}) := ⟨⟨x, hx⟩⟩
  have hn := exists_ne_of_injective_rationalPullback
    (f.comp (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a)) hy hi
  have hd : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ) ∞
      (f.comp (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a)) := by
    exact hf.comp (contMDiff_fibreToTube hp a A.contMDiff_val)
  exact surjective_of_proper_nonconstant_to_curve hd
    (f.comp (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a)).continuous.isProperMap hn

end ComplexGeometry
