module

import ComplexGeometry.Surface.Intersection.Index.Radical
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# Proportionality of two orthogonal isotropic lines
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι μ : Type*} {L : LineCocycle E M ι} {A : LineCocycle E M μ}
  {d : finrank ℂ E = 2}
variable {κ : Type*} {B : LineCocycle E M κ}

variable {τ : Type*}

/-- A cross product formulation also covers a numerically trivial line.
The positive reference line need not pass the curve test. -/
theorem isotropic_proportional_or_excess (hx : algebraicDimension E M = 2)
    (ha : 0 < A.intersectionNumber d A) (hl : L.intersectionNumber d L = 0)
    (hb : B.intersectionNumber d B = 0) (ho : L.intersectionNumber d B = 0)
    (J : LineCocycle E M τ) :
    A.intersectionNumber d B * L.intersectionNumber d J =
      A.intersectionNumber d L * B.intersectionNumber d J ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  let D := (B.power (A.intersectionNumber d L)).homLine (L.power (A.intersectionNumber d B))
  have hv : A.intersectionNumber d D = 0 := by
    rw [intersectionNumber_homLine_right, intersectionNumber_power_right,
      intersectionNumber_power_right, mul_comm, sub_self]
  have hs : D.intersectionNumber d D = 0 := by
    simp only [D, intersectionNumber_homLine_left, intersectionNumber_power_left,
      intersectionNumber_homLine_right, intersectionNumber_power_right,
      intersectionNumber_comm d B L, ho, hl, hb, mul_zero, sub_zero]
  rcases orthogonal_radical_or_excess hx ha hv hs J with h | he
  · rw [intersectionNumber_homLine_left, intersectionNumber_power_left,
      intersectionNumber_power_left] at h
    exact Or.inl (sub_eq_zero.mp h)
  exact Or.inr he

end ComplexGeometry.LineCocycle
