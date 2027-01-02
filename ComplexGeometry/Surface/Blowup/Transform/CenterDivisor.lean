module

public import ComplexGeometry.Surface.Blowup.Lift.ParametrizedLift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The divisor of a point along a parametrized curve on a surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [PreconnectedSpace B] {f : B → X} (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ f)
  (hn : ∃ y, f y ≠ a)

abbrev centerLine := (exceptionalLine e a).pullback (contMDiff_curveLift e a hf hn)

def centerSection : (centerLine e a hf hn).sections :=
  (exceptionalLine e a).pullbackSections (contMDiff_curveLift e a hf hn) (exceptionalSection e a)

theorem centerSection_eq_zero (b : B) :
    (centerSection e a hf hn).val b = 0 ↔ f b = a :=
  (exceptionalSection_zero_iff e a _).trans (by rw [blowdown_curveLift])

theorem centerSection_ne_zero : centerSection e a hf hn ≠ 0 := by
  obtain ⟨b,hb⟩ := hn
  intro h
  exact hb ((centerSection_eq_zero e a hf _ b).mp
    (congrArg (fun t : (centerLine e a hf _).sections ↦ t.val b) h))

/-- The pullback of the exceptional divisor on the parametrizing curve. -/
def centerDivisor : Function.locallyFinsupp B ℤ :=
  (centerLine e a hf hn).zeroDivisor _ (centerSection_ne_zero e a hf hn)

theorem centerDivisor_nonneg : 0 ≤ centerDivisor e a hf hn :=
  zeroDivisor_nonneg _ (centerSection_ne_zero e a hf hn)

theorem centerDivisor_support :
    support (centerDivisor e a hf hn) = f ⁻¹' {a} := by
  rw [centerDivisor,support_zeroDivisor]
  exact Set.ext (centerSection_eq_zero e a hf hn)

theorem centerDivisor_apply (b : B) :
    centerDivisor e a hf hn b = ((centerLine e a hf hn).vanishingOrder
      (centerSection e a hf hn) b).toNat :=
  zeroDivisor_apply _ (centerSection_ne_zero e a hf hn) b

end PointBlowup

end ComplexGeometry
