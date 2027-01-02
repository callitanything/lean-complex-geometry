module

import ComplexGeometry.Divisor.Multiplicity.MultiplicityPullback
import ComplexGeometry.AnalyticSet.Meridian.Local.TransverseParameter
public import ComplexGeometry.Curve.Germ.VanishingOrder
public import ComplexGeometry.Curve.Map.CurveRamification
public import ComplexGeometry.LineBundle.Section.Differential.Multiplicity

/-!
# The comparison of point multiplicity and order on a curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {L : LineCocycle ℂ B ι} (s : L.sections)

theorem orderAlong_curve {d : ℂ → B} (hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ d 0) :
    L.orderAlong s d = L.vanishingOrder s (d 0) * ramificationIndexAt d 0 :=
  curveOrderAt_comp (L.mem_sections_iff_at_index.mp s.property _) hd

theorem multiplicityAt_eq_vanishingOrder (b : B) :
    L.multiplicityAt s b = L.vanishingOrder s b := by
  apply le_antisymm
  · obtain ⟨c,h0,hc,he⟩ := exists_curveParameter_inverse b
    have hr := ramificationIndexAt_eq_one_of_leftInverse hc
      (show ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (curveParameter b) (c 0) by
        rw [h0]; exact contMDiffAt_curveParameter b) he
    have h := multiplicityAt_le_orderAlong s hc
    rwa [orderAlong_curve s hc,hr,mul_one,h0] at h
  · obtain ⟨c,h0,hc,ho⟩ := exists_orderAlong_eq_multiplicityAt s b
    have hr : 1 ≤ ramificationIndexAt c 0 := by
      apply Order.one_le_iff_ne_zero.mpr
      intro he
      exact (curveOrderAt_eq_zero ((contMDiffAt_curveParameter (c 0)).comp 0 hc)).mp he
        (curveParameter_self (c 0))
    rw [← ho,orderAlong_curve s hc,h0]
    exact le_mul_of_one_le_right zero_le hr

variable {E X κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {K : LineCocycle E X κ}
  {i : B → X} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)

theorem multiplicityAt_le_vanishingOrder (t : K.sections) (b : B) :
    K.multiplicityAt t (i b) ≤ (K.pullback hi).vanishingOrder (K.pullbackSections hi t) b :=
  (multiplicityAt_le_pullback hi t b).trans_eq (multiplicityAt_eq_vanishingOrder _ b)

end LineCocycle

end ComplexGeometry
