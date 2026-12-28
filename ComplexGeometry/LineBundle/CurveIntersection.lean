module

public import ComplexGeometry.LineBundle.HypersurfaceAdjunction
public import ComplexGeometry.LineBundle.CurveDegree

/-!
# Intersection with a compact smooth complex curve

A line is evaluated on a parametrized curve by degree of its pullback.
For a smooth effective divisor this specializes to intersection with the
divisor. When the curve is the divisor itself, the normal quotient computes
the same integer.
-/

@[expose] public noncomputable section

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
def degreeOnCurve : ℤ := (L.pullback hi).degree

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
def intersectionWith : ℤ := (D.line e).degreeOnCurve hi

theorem intersectionWith_eq {ι : Type*} {L : LineCocycle E M ι} {s : L.sections}
    (hs : LineCocycle.IsDefiningSection s S) :
    D.intersectionWith hi e = L.degreeOnCurve hi := by
  obtain ⟨d,_,_⟩ := D.existsUnique_iso e hs
  exact (d.pullback hi).degree_eq

theorem intersectionWith_eq_of_equiv (e' : E ≃ₗ[ℂ] ℂ × ℂ) :
    D.intersectionWith hi e = D.intersectionWith hi e' :=
  D.intersectionWith_eq hi e (D.isDefiningSection e')

variable (C : IsSmoothHypersurface ℂ E (range i))

/-- The intersection of a smooth curve with its own divisor. -/
def selfIntersection (_hemb : Topology.IsEmbedding i) : ℤ := C.intersectionWith hi e

variable (hemb : Topology.IsEmbedding i)
  (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i x))

include hinj

theorem selfIntersection_eq_degree_normal :
    C.selfIntersection hi e hemb = (normalLine hi).degree :=
  (C.normalIso e hi hinj).degree_eq.symm

theorem selfIntersection_eq_degree_quotient {ι : Type*} {L : LineCocycle ℂ B ι}
    (P : NormalProjection E i L) : C.selfIntersection hi e hemb = L.degree := by
  rw [C.selfIntersection_eq_degree_normal hi e hemb hinj]
  exact ((normalLineProjection e hi hinj).comparisonIso P).degree_eq

theorem adjunction_degree :
    (canonicalLine E M).degreeOnCurve hi + C.selfIntersection hi e hemb =
      (canonicalLine ℂ B).degree := by
  rw [selfIntersection,intersectionWith,← LineCocycle.degreeOnCurve_tensor]
  exact (C.adjunction e hi hinj).degree_eq

end IsSmoothHypersurface

end ComplexGeometry
