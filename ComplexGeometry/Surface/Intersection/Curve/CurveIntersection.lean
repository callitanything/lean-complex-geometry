module

import ComplexGeometry.Divisor.Hypersurface.Adjunction
public import ComplexGeometry.Curve.Degree.Basic
public import ComplexGeometry.Divisor.Hypersurface.Cartier
public import ComplexGeometry.Divisor.NormalBundle.NormalLine
import ComplexGeometry.LineBundle.Tensor.Local

/-!
# Intersection with a compact smooth complex curve

A line is evaluated on a parametrized curve by degree of its pullback.
For a smooth effective divisor this specializes to intersection with the
divisor. When the curve is the divisor itself, the normal quotient computes
the same integer. The source curve is in `Type` because line-bundle degree uses
cohomology in that universe.
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E M : Type*} {B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] {i : B → M}

variable (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)

namespace LineCocycle

variable {ι κ : Type*} (L : LineCocycle E M ι) (K : LineCocycle E M κ)

/-- Degree of the restriction of a line to a parametrized curve. -/
@[expose] def degreeOnCurve : ℤ := (L.pullback hi).degree

@[simp]
theorem degreeOnCurve_tensor :
    (L.tensor K).degreeOnCurve hi = L.degreeOnCurve hi + K.degreeOnCurve hi := by
  rw [degreeOnCurve,pullback_tensor,degree_tensor]
  rfl

@[simp]
theorem degreeOnCurve_power (n : ℤ) :
    (L.power n).degreeOnCurve hi = n * L.degreeOnCurve hi := by
  rw [degreeOnCurve,pullback_power,degree_power]
  rfl

end LineCocycle

namespace IsSmoothHypersurface

variable [IsManifold 𝓘(ℂ,E) ∞ M] [FiniteDimensional ℂ E]
  {S : Set M} (D : IsSmoothHypersurface ℂ E S) (e : E ≃ₗ[ℂ] ℂ × ℂ)

/-- Intersection with a smooth effective divisor, allowing containment. -/
@[expose] def intersectionWith : ℤ := (D.line).degreeOnCurve hi

/-- A line with a transverse defining section of the divisor computes its intersection number. -/
theorem intersectionWith_eq {ι : Type*} {L : LineCocycle E M ι} {s : L.sections}
    (hs : LineCocycle.IsDefiningSection s S) :
    D.intersectionWith hi = L.degreeOnCurve hi := by
  obtain ⟨d,_,_⟩ := D.existsUnique_iso hs
  exact (d.pullback hi).degree_eq

variable (C : IsSmoothHypersurface ℂ E (range i))

/-- The degree of the divisor line pulled back along the given parametrization. For an
embedding this is the self-intersection of its image. A non-injective parametrization can
include the multiplicity of the covering. -/
@[expose] def selfIntersection : ℤ := C.intersectionWith hi

variable (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i x))

include hinj

/-- For an immersed parametrization, self-intersection equals the normal-line degree. -/
theorem selfIntersection_eq_degree_normal :
    C.selfIntersection hi = (normalLine hi).degree :=
  (C.normalIso hi hinj).degree_eq.symm

theorem selfIntersection_eq_degree_quotient {ι : Type*} {L : LineCocycle ℂ B ι}
    (P : NormalProjection E i L) : C.selfIntersection hi = L.degree := by
  rw [C.selfIntersection_eq_degree_normal hi hinj]
  obtain ⟨b⟩ := ‹ConnectedSpace B›.toNonempty
  obtain ⟨e⟩ := C.nonempty_linearEquiv ⟨i b, mem_range_self b⟩
  exact ((normalLineProjection e hi hinj).comparisonIso P).degree_eq

/-- The canonical degree plus the divisor degree equals the canonical degree of the curve. -/
theorem adjunction_degree :
    (canonicalLine E M).degreeOnCurve hi + C.selfIntersection hi =
      (canonicalLine ℂ B).degree := by
  rw [selfIntersection,intersectionWith,← LineCocycle.degreeOnCurve_tensor]
  exact (C.adjunction hi hinj).degree_eq

end IsSmoothHypersurface

end ComplexGeometry
