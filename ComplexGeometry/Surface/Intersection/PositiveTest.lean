module

import ComplexGeometry.Surface.Intersection.BoundedDegree
import ComplexGeometry.Surface.AlgebraicDimension.CanonicalMovingGrowth
import ComplexGeometry.Surface.Classification.PositiveDimension
public import ComplexGeometry.Surface.Classification.GeneralType
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.AlgebraicDimension.PositivePencil
import ComplexGeometry.LineBundle.Twist.Basic
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# Positive intersection with systems of unbounded dimension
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
variable (d : finrank ℂ E = 2)
  {κ : Type*} {K : LineCocycle E M κ}

theorem intersection_pos_of_unbounded_sections {ι : Type} {A : LineCocycle E M ι}
    {s u : A.sections} (hs : s ≠ 0) (hf : (commonZeros s u).Finite)
    (hp : 0 < A.intersectionNumber d A)
    (hg : ∀ C : ℕ, ∃ n : ℕ, C < finrank ℂ (K.power n).sections) :
    0 < A.intersectionNumber d K := by
  by_contra! hz
  obtain ⟨C,hC⟩ := exists_finrank_bound_of_intersection_le d hs hf hp 0
  obtain ⟨n,hn⟩ := hg C
  apply hn.not_ge
  apply hC
  rw [intersectionNumber_power_right]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hz

/-- The canonical degree is positive on any line passing the curve
test whose section dimensions grow without bound. No minimality is needed. -/
theorem IsNefOnCurves.canonical_intersection_pos (h : K.IsNefOnCurves d)
    (hg : ∀ C : ℕ, ∃ n : ℕ, C < finrank ℂ (K.power n).sections)
    (ht : IsSurfaceOfGeneralType E M) : 0 < (canonicalLine E M).intersectionNumber d K := by
  obtain ⟨A,s,u,hs,hf,_,hp,_⟩ := exists_positive_pencil d ht.algebraicDimension_eq_two
  have hs' : s ≠ 0 := by
    obtain ⟨x,hx⟩ := hs.nonempty
    intro he
    exact hx (by rw [he]; rfl)
  have ha := intersection_pos_of_unbounded_sections d hs' hf hp hg
  obtain ⟨n,v,hv⟩ :=
    (eventually_nonzero_canonical_twist_of_kodairaDimension_two d ht.2 (A.power (-1))).exists
  have hh := h.intersection_nonneg (dense_nonzero hv)
  rw [intersectionNumber_comm, intersectionNumber_tensor_left,
    intersectionNumber_power_left, intersectionNumber_power_left] at hh
  by_contra! he
  have hb := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) he
  omega

end ComplexGeometry.LineCocycle
