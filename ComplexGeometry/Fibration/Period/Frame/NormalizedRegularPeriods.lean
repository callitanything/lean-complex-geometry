module

import ComplexGeometry.Fibration.IntegralFrame.IntegralFramePeriods
import ComplexGeometry.Fibration.Period.Frame.NonrealFiberPeriod
import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Sheaf.Coefficient.Map.LocalIntegralMap
public import ComplexGeometry.Sheaf.Period.Gluing.IntegralPeriods
import ComplexGeometry.Sheaf.Period.Integral.IntegralValueLift

/-!
# Normalization by an integral section on a regular open
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

variable {E F : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  (e : E ≃ₗ[ℂ] F × ℂ) {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p)
  {U : Opens B}
  (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))

variable (hc : ∀ b : U, IsPreconnected (p ⁻¹' {b.val}))

include e hd hc

variable {s : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U}
  (hprim : IsPrimitiveIntegralSection (⟨p, hp.continuous⟩ : C(X, B)) hpr s)
  (hframe : HolomorphicModule.IsFrame (holomorphicFirstDirectImage hp) (localIntegralToHolomorphic hp U s))

include hprim hframe

theorem exists_normalizedPeriods_of_regular :
    ∃ P : IntegralPeriods (⟨p, hp.continuous⟩ : C(X, B)) hpr U, P.IsNormalized s ∧
      ∀ {V : Opens B} (e : V ≤ U) (t : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) V),
        P.period e t • localIntegralToHolomorphic hp V (integralFirstRestrict _ e s) =
          localIntegralToHolomorphic hp V t := by
  obtain ⟨P, hone, hrel⟩ := exists_integralPeriods_of_frame hp hpr hframe
  refine ⟨P, ⟨hprim, hone, ?_⟩, hrel⟩
  intro b d hpair
  obtain ⟨V, j, hb, t, ht⟩ := exists_integralFirstValue (⟨p, hp.continuous⟩ : C(X, B)) hpr b d
  have hreg : ∀ x, p x = b.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := by
    intro x hx
    apply hd x
    rw [hx]
    exact b.property
  let A := regularFiberAtlas e hp b.val hreg
  let : ChartedSpace F ↥(p ⁻¹' {b.val}) := A.chartedSpace
  let : IsManifold 𝓘(ℂ, F) ∞ ↥(p ⁻¹' {b.val}) := A.isManifold
  let : PreconnectedSpace ↥(p ⁻¹' {b.val}) := Subtype.preconnectedSpace (hc b)
  have hpair' : IsIntegerBasisPair
      (integralFirstValue (⟨p, hp.continuous⟩ : C(X, B)) hpr b.val hb (integralFirstRestrict _ j s))
      (integralFirstValue (⟨p, hp.continuous⟩ : C(X, B)) hpr b.val hb t) := by
    simpa only [integralFirstValue_restrict, ht] using hpair
  have hn := im_ne_zero_of_fiber_period hp hpr b.val A.contMDiff_val hb hpair' (P.period j t) (hrel j t)
  simpa only [P.period_apply, ht] using hn

end ComplexGeometry
