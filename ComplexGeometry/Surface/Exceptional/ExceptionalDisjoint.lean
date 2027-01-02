module

import ComplexGeometry.Surface.Exceptional.ExceptionalIntersection
import ComplexGeometry.Surface.Intersection.Curve.DegreeOnPair
import ComplexGeometry.Fibration.Canonical.CanonicalEffectivity
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Surface.Exceptional.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Disjointness of distinct exceptional curves in nonnegative Kodaira dimension
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

namespace IsExceptionalCurveOfFirstKind

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [FiniteDimensional ℂ E] {i j : RiemannSphere → X}
  (C : IsExceptionalCurveOfFirstKind E i) (D : IsExceptionalCurveOfFirstKind E j)
  (hd : Module.finrank ℂ E = 2)

include C D hd

/-- A single nonzero pluricanonical section of positive degree suffices. -/
theorem disjoint_of_section [PreconnectedSpace X] {m : ℤ} (hm : 0 < m)
    {s : ((canonicalLine E X).power m).sections} (hs : s ≠ 0) (hne : range i ≠ range j) :
    Disjoint (range i) (range j) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hC := C.intersectionWith_pos_of_mem D hd hne hx hy
  have hD := D.intersectionWith_pos_of_mem C hd (Ne.symm hne) hy hx
  have h := LineCocycle.degreeOnCurve_add_nonneg C.holomorphic D.holomorphic
    (C.toIsEmbeddedRationalCurve.isSmoothHypersurface hd)
    (D.toIsEmbeddedRationalCurve.isSmoothHypersurface hd)
    (by rw [C.intersectionWith_self hd]; omega)
    (by rw [D.intersectionWith_self hd]; omega) hs
  rw [LineCocycle.degreeOnCurve_power, LineCocycle.degreeOnCurve_power,
    C.canonical_degree hd, D.canonical_degree hd] at h
  omega

theorem disjoint [CompactSpace X] [ConnectedSpace X]
    (hk : kodairaDimension E X ≠ ⊥) (hne : range i ≠ range j) :
    Disjoint (range i) (range j) := by
  obtain ⟨m,hm,s,hs⟩ := kodairaDimension_ne_bot_iff_exists_section.mp hk
  exact C.disjoint_of_section D hd (Int.natCast_pos.mpr hm) hs hne

theorem range_eq_of_mem [CompactSpace X] [ConnectedSpace X]
    (hk : kodairaDimension E X ≠ ⊥) {x : X} (hx : x ∈ range i) (hy : x ∈ range j) :
    range i = range j := by
  by_contra hn
  exact Set.disjoint_left.mp (C.disjoint D hd hk hn) hx hy

end IsExceptionalCurveOfFirstKind

end ComplexGeometry
