module

import ComplexGeometry.Sheaf.Comparison.Real.RefinedPeriod
import ComplexGeometry.Algebra.AlternatingForm.PeriodAreaProjection
import ComplexGeometry.Sheaf.Period.Rational.ThreePeriods
import ComplexGeometry.Sheaf.Period.Rational.RationalAxes
import ComplexGeometry.Sheaf.Period.Rational.PeriodCharacters
public import ComplexGeometry.Sheaf.Comparison.Real.SquareImaginary
public import ComplexGeometry.Sheaf.Period.Rational.TwistedCech
public import ComplexGeometry.Topology.Betti.Basic
public import ComplexGeometry.Topology.Cohomology.Cech.CupTransition

/-!
# A rational triangular lift from a comparison of imaginary parts
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module
open ANNS.ChapterII Singular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X] [PreconnectedSpace X]

/-- Three independent real periods give a nonzero alternating area.
Projecting its locally constant primitive to rational coefficients
produces a lift on the very same defining cover. -/
theorem HasSquareImaginaryComparison.exists_independent_lift
    (h : HasSquareImaginaryComparison E X)
    (hb : firstBettiNumber X = 3) (hq : finrank ℂ (holomorphicCohomology E X 1) = 2) :
    ∃ (U : X → Opens X) (hu : iSup U = ⊤) (x y : A (GX (TopCat.of X) ℚ) U 1)
      (hx : d (GX (TopCat.of X) ℚ) U 1 x = 0) (hy : d (GX (TopCat.of X) ℚ) U 1 y = 0),
      LinearIndependent ℝ ![rationalCechClass E hu x hx,rationalCechClass E hu y hy] ∧
      ∃ c, IsTwistedLift x y c := by
  obtain ⟨u,φ,hi,hφ,i,j,hij⟩ :=
    exists_three_periods_nonzero_area (E := E) hb.ge (by omega)
  obtain ⟨U,hu,t,ht,c,a,he,ha,hc⟩ :=
    h.exists_period_area_cochain (by rw [hb,hq]; norm_num) (integralTupleClass u) φ hφ
  obtain ⟨l,x,y,_,hyi,hxj,hyj,hd⟩ := exists_rational_period_area φ hij ha
  refine ⟨U,hu,characterCochain x t,characterCochain y t,characterCochain_closed x ht,
    characterCochain_closed y ht,
    linearIndependent_rationalCechClass_of_axes hu ht he hi x y hyi hxj hyj,
    exists_twistedLift_of_characters ht x y c l ?_⟩
  intro i j k p hi hj hk
  rw [hc i j k p hi hj hk,hd]

end ComplexGeometry
