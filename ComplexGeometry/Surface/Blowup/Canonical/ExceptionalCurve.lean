module

public import ComplexGeometry.Surface.Blowup.Canonical.Ramification
public import ComplexGeometry.LineBundle.Pullback.PullbackConstant
public import ComplexGeometry.LineBundle.Tensor.Evaluation
public import ComplexGeometry.Surface.Exceptional.RationalIntersection
public import ComplexGeometry.LineBundle.Canonical.Jacobian
public import ComplexGeometry.Surface.Blowup.Canonical.Exceptional
public import ComplexGeometry.Surface.Blowup.Canonical.Modification
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The canonical bundle and the exceptional curve of a point blow-up

Restrict the relative canonical line to the exceptional curve. Adjunction
then determines its degree without a choice of a normal frame.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
variable [T2Space X] [IsManifold 𝓘(ℂ, E) ∞ X]
variable [FiniteDimensional ℂ E]

open LineCocycle

/-- The line of the exceptional divisor in the chosen linear coordinates. -/
abbrev exceptionalLine := (isSmoothHypersurface e a).line

/-- The relative canonical isomorphism taking the canonical section to the Jacobian. -/
def relativeCanonicalIso :
    (exceptionalLine e a).Iso (((canonicalLine E X).pullback (contMDiff_blowdown e a)).homLine
      (canonicalLine E (PointBlowup e a))) :=
  ((isSmoothHypersurface e a).existsUnique_iso
    (isDefiningSection_jacobianHom e a)).choose

theorem relativeCanonicalIso_section :
    (relativeCanonicalIso e a).sectionsEquiv
      ((isSmoothHypersurface e a).canonicalSection) =
        jacobianHom (contMDiff_blowdown e a) :=
  ((isSmoothHypersurface e a).existsUnique_iso
    (isDefiningSection_jacobianHom e a)).choose_spec.1

/-- The canonical bundle of the blow-up is twisted by the exceptional divisor. -/
def canonicalIso :
    (((canonicalLine E X).pullback (contMDiff_blowdown e a)).tensor
      (exceptionalLine e a)).Iso (canonicalLine E (PointBlowup e a)) :=
  ((Iso.refl _).tensor (relativeCanonicalIso e a)).trans (tensorHomIso _ _)

omit [FiniteDimensional ℂ E] in
theorem degreeOnCurve_pullback {ι : Type*} (L : LineCocycle E X ι) :
    (L.pullback (contMDiff_blowdown e a)).degreeOnCurve (contMDiff_exceptional e a) = 0 :=
  (L.isTrivial_pullback_const (F := ℂ) (Y := RiemannSphere) a).degree_eq_zero

theorem canonical_degree_eq_selfIntersection :
    (canonicalLine E (PointBlowup e a)).degreeOnCurve (contMDiff_exceptional e a) =
      (isEmbeddedRationalCurve e a).selfIntersection (finrank_eq_two e) := by
  let C := isEmbeddedRationalCurve e a
  have h := (C.isSmoothHypersurface (finrank_eq_two e)).intersectionWith_eq
    C.holomorphic
    (isDefiningSection_jacobianHom e a)
  rw [homLine, degreeOnCurve_tensor, degreeOnCurve_power, degreeOnCurve_pullback,
    mul_zero, zero_add] at h
  exact h.symm

theorem selfIntersection :
    (isEmbeddedRationalCurve e a).selfIntersection (finrank_eq_two e) = -1 := by
  have h := (isEmbeddedRationalCurve e a).adjunction_degree (finrank_eq_two e)
  rw [canonical_degree_eq_selfIntersection e a] at h
  omega

theorem isExceptionalCurveOfFirstKind : IsExceptionalCurveOfFirstKind E (exceptional e a) :=
  ((isEmbeddedRationalCurve e a).exceptional_iff (finrank_eq_two e)).mpr (selfIntersection e a)

theorem not_isMinimalSurface : ¬ IsMinimalSurface E (PointBlowup e a) :=
  fun h ↦ h.no_exceptional _ (isExceptionalCurveOfFirstKind e a)

end PointBlowup

end ComplexGeometry
