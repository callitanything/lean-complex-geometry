module

import ComplexGeometry.Surface.Exceptional.MeetingCurves
import ComplexGeometry.Surface.Elliptic.Canonical.BaseMap
import ComplexGeometry.Surface.AlgebraicDimension.One.VerticalDegree
import ComplexGeometry.Surface.AlgebraicDimension.One.Fibration
import ComplexGeometry.Divisor.Component.NegativeRestriction
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Exceptional.Basic
import ComplexGeometry.Surface.Exceptional.ExceptionalIntersection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Distinct exceptional curves are disjoint in algebraic dimension at most one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsExceptionalCurveOfFirstKind

open Module LineCocycle

open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {i j : RiemannSphere → X}
  (C : IsExceptionalCurveOfFirstKind E i) (D : IsExceptionalCurveOfFirstKind E j)
  (d : finrank ℂ E = 2)

include C D d

theorem disjoint_of_algebraicDimension_one
    (ha : algebraicDimension E X = 1) (hne : range i ≠ range j) :
    Disjoint (range i) (range j) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨B,t,c,a,u,k,v,n,p,f⟩ := exists_ellipticFibration_of_algebraicDimension_one d ha
  obtain ⟨A,w,hw⟩ := f.exists_hom_canonical_from_base
  have h := C.degree_sum_nonneg_of_meeting D d hne hx hy hw
  rw [degreeOnCurve_homLine,degreeOnCurve_homLine,C.canonical_degree d,D.canonical_degree d,
    f.degreeOnExceptional_pullback_eq_zero ha.le C A,
    f.degreeOnExceptional_pullback_eq_zero ha.le D A] at h
  omega

theorem disjoint_of_algebraicDimension_le_one
    (ha : algebraicDimension E X ≤ 1) (hne : range i ≠ range j) :
    Disjoint (range i) (range j) := by
  rcases ha.eq_or_lt with h|h
  · exact C.disjoint_of_algebraicDimension_one D d h hne
  exact C.disjoint_of_algebraicDimension_zero D d (Cardinal.lt_one_iff.mp h) hne

end ComplexGeometry.IsExceptionalCurveOfFirstKind
