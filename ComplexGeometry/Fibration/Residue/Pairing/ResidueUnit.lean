module

import ComplexGeometry.Fibration.Residue.Pairing.TracePairingUnit
public import ComplexGeometry.Fibration.Residue.Trace.ResidueMultiplier
public import ComplexGeometry.Fibration.Residue.Trace.OpenResidueTrace
import ComplexGeometry.Curve.Trace.OpenTraceCoefficient

/-!
# Detecting a unit by the order of the two-form along a horizontal branch
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti.RiemannSurface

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

variable (η : (canonicalLine E M).sections) {b : B}

theorem residueTraceOn_eq_trace_multiplier (U : Opens B)
    (v : (L.pullback hj).sectionsOn (fiberTube (hp.comp hj).continuous U)) :
    residueTraceOn e hp s hj hz hdj hds hcl hf U
      ((canonicalLine E M).toOpen (fiberTube hp.continuous U) η) v =
    differentialTraceOn (hp.comp hj) hcl hf U
      ((residueMultiplier e s hj hz hdj hds η).mapOn _ v) := by
  rw [residueTraceOn_apply]
  apply congrArg
  apply Subtype.ext
  funext y
  erw [residueFormOn_apply, toOpen_apply, Hom.mapOn_apply, residueMultiplier_apply]
  rw [neg_mul, neg_mul, mul_assoc]
  rfl

theorem exists_residueTraceOn_eq_one {x : D} (hx : (p ∘ j) x = b)
    (hlt : ((canonicalLine E M).pullback hj).vanishingOrder ((canonicalLine E M).pullbackSections hj η) x <
      localMultiplicity (p ∘ j) x) :
    ∃ (U : Opens B) (hb : b ∈ U)
      (v : (L.pullback hj).sectionsOn (fiberTube (hp.comp hj).continuous U)),
      (residueTraceOn e hp s hj hz hdj hds hcl hf U
        ((canonicalLine E M).toOpen (fiberTube hp.continuous U) η) v).val ⟨b,hb⟩ = 1 := by
  obtain ⟨U,hb,v,hv⟩ := exists_differentialTraceOn_eq_one (hp.comp hj) hcl hf
    (residueMultiplier e s hj hz hdj hds η) hx
    ((residueMultiplier_vanishingOrder e s hj hz hdj hds η x).trans_lt hlt)
  exact ⟨U,hb,v,by rw [residueTraceOn_eq_trace_multiplier, hv]⟩

theorem exists_residueTraceOn_ne_zero_iff :
    (∃ (U : Opens B) (hb : b ∈ U)
      (v : (L.pullback hj).sectionsOn (fiberTube (hp.comp hj).continuous U)),
      (residueTraceOn e hp s hj hz hdj hds hcl hf U
        ((canonicalLine E M).toOpen (fiberTube hp.continuous U) η) v).val ⟨b,hb⟩ ≠ 0) ↔
    ∃ x, (p ∘ j) x = b ∧
      ((canonicalLine E M).pullback hj).vanishingOrder ((canonicalLine E M).pullbackSections hj η) x <
        localMultiplicity (p ∘ j) x := by
  simp only [residueTraceOn_eq_trace_multiplier, exists_differentialTraceOn_ne_zero_iff,
    residueMultiplier_vanishingOrder]

end LineCocycle

end ComplexGeometry
