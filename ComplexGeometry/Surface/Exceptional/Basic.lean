module

import ComplexGeometry.Divisor.NormalBundle.NormalLineIso
import ComplexGeometry.Curve.Sphere.LineBundle.Canonical
public import ComplexGeometry.Curve.Sphere.LineBundle.LinearForm
public import ComplexGeometry.Divisor.NormalBundle.NormalLine
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Picard.Pullback

/-!
# Embedded rational curves and minimal complex surfaces

Self-intersection of a smooth rational curve is read from its holomorphic
normal quotient. The condition of the first kind specifies the line
of degree minus one on the projective line.
-/

public noncomputable section

open Function Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

open RiemannSphere
open scoped ComplexGeometry.RiemannSphere

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- A parametrization of a smooth rational curve by the projective line. -/
structure IsEmbeddedRationalCurve (i : RiemannSphere → M) : Prop where
  holomorphic : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i
  embedding : Topology.IsEmbedding i
  immersion : ∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i x)

variable [IsManifold 𝓘(ℂ,E) ∞ M]

/-- The integer describing the normal line of a smooth rational curve. -/
@[expose] def HasNormalDegree (i : RiemannSphere → M) (n : ℤ) : Prop :=
  Nonempty (NormalProjection E i (hyperplane.power n))

/-- An exceptional curve of the first kind, with its parametrization. -/
structure IsExceptionalCurveOfFirstKind (i : RiemannSphere → M) : Prop
    extends IsEmbeddedRationalCurve E i where
  normal : HasNormalDegree E i (-1)

/-- Minimality is the absence of smooth rational curves of normal degree minus one.
This definition also applies to noncompact surfaces. -/
structure IsMinimalSurface (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M] : Prop where
  hausdorff : T2Space M
  /-- The chart model has complex dimension two, also for a noncompact minimal surface. -/
  dimension : finrank ℂ E = 2
  no_exceptional : ∀ i : RiemannSphere → M, ¬ IsExceptionalCurveOfFirstKind E i

variable {E} {i : RiemannSphere → M}

theorem IsEmbeddedRationalCurve.hasNormalDegree_iff (C : IsEmbeddedRationalCurve E i)
    [FiniteDimensional ℂ E] (hd : finrank ℂ E = 2) (n : ℤ) :
    HasNormalDegree E i n ↔ (normalLine C.holomorphic).picardClass = hyperplane.picardClass ^ n := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,hd])
  rw [HasNormalDegree,NormalProjection.nonempty_iff e C.holomorphic C.immersion,
    LineCocycle.picardClass_power,eq_comm]

/-- The usual adjunction relation for a rational curve with prescribed normal degree. -/
theorem IsEmbeddedRationalCurve.canonical_restriction_iff (C : IsEmbeddedRationalCurve E i)
    [FiniteDimensional ℂ E] (hd : finrank ℂ E = 2) (n : ℤ) :
    HasNormalDegree E i n ↔ ((canonicalLine E M).pullback C.holomorphic).picardClass =
      hyperplane.picardClass ^ (-2 - n) := by
  rw [C.hasNormalDegree_iff hd,normalLine_picardClass,canonical_picardClass,
    zpow_sub,inv_mul_eq_iff_eq_mul,eq_mul_inv_iff_mul_eq]
  exact eq_comm

theorem IsExceptionalCurveOfFirstKind.canonical_restriction (C : IsExceptionalCurveOfFirstKind E i)
    [FiniteDimensional ℂ E] (hd : finrank ℂ E = 2) :
    ((canonicalLine E M).pullback C.holomorphic).picardClass = hyperplane.picardClass ^ (-1 : ℤ) := by
  simpa using (C.toIsEmbeddedRationalCurve.canonical_restriction_iff hd (-1)).mp C.normal

end ComplexGeometry
