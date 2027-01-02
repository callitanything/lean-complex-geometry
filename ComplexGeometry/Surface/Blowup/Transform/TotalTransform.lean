module

import ComplexGeometry.Surface.Blowup.Transform.Arc
import ComplexGeometry.Divisor.Multiplicity.MultiplicityPullback
import ComplexGeometry.Divisor.Multiplicity.MaximalDivision
public import ComplexGeometry.Surface.Blowup.Canonical.ExceptionalCurve
public import ComplexGeometry.LineBundle.Section.Differential.Multiplicity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Multiplicity as the upper bound on exceptional factors of the total transform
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

abbrev exceptionalSection : (exceptionalLine e a).sections :=
  (isSmoothHypersurface e a).canonicalSection

theorem isDefiningSection_exceptional :
    IsDefiningSection (exceptionalSection e a) (range (exceptional e a)) :=
  (isSmoothHypersurface e a).isDefiningSection

theorem exceptionalSection_zero_iff (p : PointBlowup e a) :
    (exceptionalSection e a).val p = 0 ↔ blowdown e a p = a := by
  rw [(isDefiningSection_exceptional e a).zero_iff,range_exceptional]
  rfl

abbrev totalTransform : (L.pullback (contMDiff_blowdown e a)).sections :=
  L.pullbackSections (contMDiff_blowdown e a) s

omit [FiniteDimensional ℂ E] in
theorem exists_arc_multiplicity :
    ∃ d : ℂ → PointBlowup e a, d 0 ∈ range (exceptional e a) ∧
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ d 0 ∧
      (L.pullback (contMDiff_blowdown e a)).orderAlong (totalTransform e a s) d =
        L.multiplicityAt s a := by
  obtain ⟨c,h0,hc,ho⟩ := exists_orderAlong_eq_multiplicityAt s a
  obtain ⟨d,hd,he⟩ := exists_lift_germ e a hc
  refine ⟨d, ?_, hd, (orderAlong_congr s he).trans ho⟩
  rw [range_exceptional]
  exact he.eq_of_nhds.trans h0

theorem le_multiplicityAt_of_divides {n : ℕ}
    (h : DividesSection ((exceptionalLine e a).powSection (exceptionalSection e a) n)
      (totalTransform e a s)) : (n : ℕ∞) ≤ L.multiplicityAt s a := by
  obtain ⟨d,h0,hd,ho⟩ := exists_arc_multiplicity e a s
  exact (powSection_le_orderAlong h hd
    (((isDefiningSection_exceptional e a).zero_iff _).mpr h0)).trans_eq ho

end PointBlowup

end ComplexGeometry
