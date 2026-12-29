module

public import ComplexGeometry.Surface.Exceptional.ExceptionalDisjoint
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.Intersection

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
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,d])
  have hC := C.intersectionWith_pos_of_mem D d e hne hx hy
  have hD := D.intersectionWith_pos_of_mem C d e (Ne.symm hne) hy hx
  exact degreeOnCurve_add_nonneg C.holomorphic D.holomorphic
    (C.isSmoothHypersurface d) (D.isSmoothHypersurface d) e
    (by rw [C.intersectionWith_self d e]; omega)
    (by rw [D.intersectionWith_self d e]; omega) hs

/-- Two meeting exceptional curves would give an effective line of
nonnegative square pairing negatively with the canonical line. -/
theorem disjoint_of_algebraicDimension_zero
    (ha : algebraicDimension E X = 0) (hne : range i ≠ range j) :
    Disjoint (range i) (range j) := by
  rw [Set.disjoint_left]
  intro x hx hy
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,d])
  let I := C.isSmoothHypersurface d
  let J := D.isSmoothHypersurface d
  let A := (I.line e).tensor (J.line e)
  let s := (I.line e).tensorSections (J.line e) (I.canonicalSection e) (J.canonicalSection e)
  have hs : s ≠ 0 := by
    apply tensorSections_ne_zero
    · obtain ⟨z,hz⟩ := (I.isDefiningSection e).dense_ne_zero.nonempty
      exact fun he ↦ hz (congrArg (fun t : (I.line e).sections ↦ t.val z) he)
    · obtain ⟨z,hz⟩ := (J.isDefiningSection e).dense_ne_zero.nonempty
      exact fun he ↦ hz (congrArg (fun t : (J.line e).sections ↦ t.val z) he)
  have pair {κ : Type} (L : LineCocycle E X κ) :
      L.intersectionNumber d A = L.degreeOnCurve C.holomorphic + L.degreeOnCurve D.holomorphic := by
    unfold A
    rw [intersectionNumber_tensor_right,
      intersectionNumber_eq_degreeOnCurve d _ C.holomorphic C.embedding C.immersion (I.isDefiningSection e),
      intersectionNumber_eq_degreeOnCurve d _ D.holomorphic D.embedding D.immersion (J.isDefiningSection e)]
  have hsq : 0 ≤ A.intersectionNumber d A := by
    rw [pair]
    exact C.degree_sum_nonneg_of_meeting D d hne hx hy hs
  have h := intersectionNumber_eq_zero_of_algebraicDimension_zero d ha hs hsq (canonicalLine E X)
  rw [pair,C.canonical_degree d,D.canonical_degree d] at h
  omega

end ComplexGeometry.IsExceptionalCurveOfFirstKind
