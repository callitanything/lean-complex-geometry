module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.Intersection
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.Intersection.Curve.CurveIntersection
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Curve.Divisor.ZeroDivisorOperations
import ComplexGeometry.Surface.Exceptional.ExceptionalIntersection
import ComplexGeometry.Surface.Intersection.Curve.DegreeOnPair

/-!
# The effective sum of two meeting exceptional curves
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

omit [CompactSpace X] in
theorem degree_sum_nonneg_of_meeting
    (hne : range i ≠ range j) {x : X} (hx : x ∈ range i) (hy : x ∈ range j)
    {κ : Type*} {L : LineCocycle E X κ} {s : L.sections} (hs : s ≠ 0) :
    0 ≤ L.degreeOnCurve C.holomorphic + L.degreeOnCurve D.holomorphic := by
  have hC := C.intersectionWith_pos_of_mem D d hne hx hy
  have hD := D.intersectionWith_pos_of_mem C d (Ne.symm hne) hy hx
  exact degreeOnCurve_add_nonneg C.holomorphic D.holomorphic
    (C.isSmoothHypersurface d) (D.isSmoothHypersurface d)
    (by rw [C.intersectionWith_self d]; omega)
    (by rw [D.intersectionWith_self d]; omega) hs

/-- Two meeting exceptional curves would give an effective line of
nonnegative square pairing negatively with the canonical line. -/
theorem disjoint_of_algebraicDimension_zero
    (ha : algebraicDimension E X = 0) (hne : range i ≠ range j) :
    Disjoint (range i) (range j) := by
  rw [Set.disjoint_left]
  intro x hx hy
  let I := C.isSmoothHypersurface d
  let J := D.isSmoothHypersurface d
  let A := (I.line).tensor (J.line)
  let s := (I.line).tensorSections (J.line) (I.canonicalSection) (J.canonicalSection)
  have hs : s ≠ 0 := by
    apply tensorSections_ne_zero
    · obtain ⟨z,hz⟩ := (I.isDefiningSection).dense_ne_zero.nonempty
      exact fun he ↦ hz (congrArg (fun t : (I.line).sections ↦ t.val z) he)
    · obtain ⟨z,hz⟩ := (J.isDefiningSection).dense_ne_zero.nonempty
      exact fun he ↦ hz (congrArg (fun t : (J.line).sections ↦ t.val z) he)
  have pair {κ : Type} (L : LineCocycle E X κ) :
      L.intersectionNumber d A = L.degreeOnCurve C.holomorphic + L.degreeOnCurve D.holomorphic := by
    unfold A
    rw [intersectionNumber_tensor_right,
      intersectionNumber_eq_degreeOnCurve d _ C.holomorphic C.embedding C.immersion (I.isDefiningSection),
      intersectionNumber_eq_degreeOnCurve d _ D.holomorphic D.embedding D.immersion (J.isDefiningSection)]
  have hsq : 0 ≤ A.intersectionNumber d A := by
    rw [pair]
    exact C.degree_sum_nonneg_of_meeting D d hne hx hy hs
  have h := intersectionNumber_eq_zero_of_algebraicDimension_zero d ha hs hsq (canonicalLine E X)
  rw [pair,C.canonical_degree d,D.canonical_degree d] at h
  omega

end ComplexGeometry.IsExceptionalCurveOfFirstKind
