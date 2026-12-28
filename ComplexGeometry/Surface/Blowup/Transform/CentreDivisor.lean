module

public import ComplexGeometry.Surface.Blowup.Lift.ParametrizedLift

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

abbrev centreLine := (exceptionalLine e a).pullback (contMDiff_curveLift e a hf hn)

def centreSection : (centreLine e a hf hn).sections :=
  (exceptionalLine e a).pullbackSections (contMDiff_curveLift e a hf hn) (exceptionalSection e a)

theorem centreSection_eq_zero (b : B) :
    (centreSection e a hf hn).val b = 0 ↔ f b = a :=
  (exceptionalSection_zero_iff e a _).trans (by rw [blowdown_curveLift])

theorem centreSection_ne_zero : centreSection e a hf hn ≠ 0 := by
  obtain ⟨b,hb⟩ := hn
  intro h
  exact hb ((centreSection_eq_zero e a hf _ b).mp
    (congrArg (fun t : (centreLine e a hf _).sections ↦ t.val b) h))

/-- The pullback of the exceptional divisor on the parametrizing curve. -/
def centreDivisor : Function.locallyFinsupp B ℤ :=
  (centreLine e a hf hn).zeroDivisor _ (centreSection_ne_zero e a hf hn)

theorem centreDivisor_nonneg : 0 ≤ centreDivisor e a hf hn :=
  zeroDivisor_nonneg _ (centreSection_ne_zero e a hf hn)

theorem centreDivisor_support :
    support (centreDivisor e a hf hn) = f ⁻¹' {a} := by
  rw [centreDivisor,support_zeroDivisor]
  exact Set.ext (centreSection_eq_zero e a hf hn)

theorem centreDivisor_apply (b : B) :
    centreDivisor e a hf hn b = ((centreLine e a hf hn).vanishingOrder
      (centreSection e a hf hn) b).toNat :=
  zeroDivisor_apply _ (centreSection_ne_zero e a hf hn) b

end PointBlowup

end ComplexGeometry
