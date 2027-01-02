module

import ComplexGeometry.Surface.Intersection.OrthogonalDivisor
import ComplexGeometry.Surface.Intersection.OrthogonalTest
import ComplexGeometry.Surface.Intersection.NonnegativeSystems
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
import ComplexGeometry.Surface.AlgebraicDimension.PositivePencil

/-!
# Negative powers of a line of nonnegative degree on every curve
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
variable {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {s : L.sections} {t : K.sections}
variable {d : finrank ℂ E = 2} {μ : Type*} {A : LineCocycle E M μ}
  {u : A.sections}

omit [ConnectedSpace M] [CompactSpace M] [T2Space M] in
theorem exists_centered_second_excess
    (h : finrank ℂ (L.homLine (canonicalLine E M)).sections < finrank ℂ (L.cohomology 2)) :
    ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  refine ⟨L.centered,?_⟩
  rwa [(L.centeredIso.homLineCongr (canonicalLine E M)).finrank_eq,
    (moduleCohomologyEquiv 2 L.centeredIso.moduleIso).finrank_eq]

theorem IsNefOnCurves.exists_excess_of_negative_power_zero (h : L.IsNefOnCurves d)
    (ha : algebraicDimension E M = 2) {e : ℤ} (he : e < 0)
    {v : (L.power e).sections} (hv : v ≠ 0) {x : M} (hx : v.val x = 0) :
    ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  obtain ⟨A,u,w,hu,hf,_,hp,_⟩ := exists_positive_pencil d ha
  have g := isNefOnCurves_of_pencil d hf
  have hu' : u ≠ 0 := by
    obtain ⟨y,hy⟩ := hu.nonempty
    intro eq
    exact hy (by rw [eq]; rfl)
  obtain ⟨m,n,hpos,hzero⟩ := exists_second_cohomology_of_orthogonal_divisor ha g hp hv hx
    (by rw [intersectionNumber_power_left, h.intersection_zero_of_negative_power g hu' hp he hv A,
      mul_zero])
    (by rw [intersectionNumber_power_left,
      h.intersection_zero_of_negative_power g hu' hp he hv (L.power e), mul_zero])
    (by rw [intersectionNumber_power_left,
      h.intersection_zero_of_negative_power g hu' hp he hv (canonicalLine E M), mul_zero])
  exact exists_centered_second_excess (hzero.trans_lt hpos)

end ComplexGeometry.LineCocycle
