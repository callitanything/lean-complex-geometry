module

public import ComplexGeometry.Surface.Blowup.Transform.TransformOrder
public import ComplexGeometry.Divisor.Multiplicity.CurveMultiplicity
public import ComplexGeometry.Divisor.Component.NegativeRestriction

/-!
# The tangent divisor of a section on the exceptional projective line

The restriction of the strict transform is nonzero. Its zero divisor
records all tangent directions, counted with multiplicity.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

open LineCocycle

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  {ι : Type*} {L : LineCocycle E X ι} (s : L.sections)
  (hs : L.multiplicityAt s a ≠ ⊤)

theorem exceptionalLine_degree :
    (exceptionalLine e a).degreeOnCurve (contMDiff_exceptional e a) = -1 :=
  (((isSmoothHypersurface e a).intersectionWith_eq_of_equiv (contMDiff_exceptional e a)
    e.toLinearEquiv (LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ)
      (by simp [Module.finrank_prod,finrank_eq_two e]))).trans (selfIntersection e a))

theorem transformLine_degree (L : LineCocycle E X ι) (n : ℕ) :
    (transformLine e a L n).degreeOnCurve (contMDiff_exceptional e a) = n := by
  rw [transformLine, degreeOnCurve_homLine, degreeOnCurve_power,degreeOnCurve_pullback,
    exceptionalLine_degree]
  ring

abbrev tangentLine := (strictTransformLine e a s).pullback (contMDiff_exceptional e a)

def tangentSection : (tangentLine e a s).sections :=
  (strictTransformLine e a s).pullbackSections (contMDiff_exceptional e a)
    (strictTransform e a s hs)

theorem tangentSection_ne_zero : tangentSection e a s hs ≠ 0 := by
  obtain ⟨b,hb⟩ := exists_ne_zero_exceptional e a s hs
  exact fun h ↦ hb (congrArg (fun t : (tangentLine e a s).sections ↦ t.val b) h)

/-- The divisor of contacts of the strict transform with the exceptional line. -/
def tangentDivisor : Function.locallyFinsupp RiemannSphere ℤ :=
  (tangentLine e a s).zeroDivisor _ (tangentSection_ne_zero e a s hs)

theorem tangentDivisor_nonneg : 0 ≤ tangentDivisor e a s hs :=
  zeroDivisor_nonneg _ (tangentSection_ne_zero e a s hs)

theorem tangentDivisor_degree :
    CurveDivisor.degree (tangentDivisor e a s hs) = (L.multiplicityAt s a).toNat :=
  (degree_zeroDivisor (tangentSection_ne_zero e a s hs)).trans (transformLine_degree e a L _)

theorem tangentDivisor_support :
    support (tangentDivisor e a s hs) =
      {b | (strictTransform e a s hs).val (exceptional e a b) = 0} :=
  support_zeroDivisor _ _

theorem multiplicityAt_exceptional_le_order (b : RiemannSphere) :
    (strictTransformLine e a s).multiplicityAt (strictTransform e a s hs) (exceptional e a b) ≤
      (tangentLine e a s).vanishingOrder (tangentSection e a s hs) b :=
  multiplicityAt_le_vanishingOrder (contMDiff_exceptional e a) (strictTransform e a s hs) b

end PointBlowup

end ComplexGeometry
