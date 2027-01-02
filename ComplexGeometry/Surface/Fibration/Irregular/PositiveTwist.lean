module

public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Surface.Fibration.Divisor.NefCanonicalGenus
import ComplexGeometry.Surface.Fibration.Intersection.BaseDegree
import ComplexGeometry.Surface.Fibration.Wronskian.CohomologyGrowth
import ComplexGeometry.Surface.Fibration.Wronskian.TwistedEstimate
import ComplexGeometry.Surface.Intersection.NegativePower

/-!
# Sections after a twist of positive degree on the base
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CurveDivisor

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2}
  (ha : algebraicDimension E X = 2)
  (h : (canonicalLine E X).IsNefOnCurves d)
  (hk : kodairaDimension E X = ⊥)
variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [CompactSpace C] [ConnectedSpace C] [T2Space C] [Nontrivial C] {p : X → C}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hz : canonicalSquare X d = 0) (hq : finrank ℂ (holomorphicCohomology E X 1) = 1)

include ha h hk hp hs hz hq

theorem positive_twist_sections_or_excess {m : ℕ} (hm : 0 < m)
    {κ : Type*} {A : LineCocycle ℂ C κ} (hA : 0 < A.degree) :
    0 < finrank ℂ ((A.pullback hp).tensor ((canonicalLine E X).power m)).sections ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) := by
  obtain ⟨b⟩ : Nonempty C := inferInstance
  have hf := canonical_intersection_fiber_pos_of_nef_of_bot ha h hk hp hs b
  let F := (line (point b)).pullback hp
  let P := A.pullback hp
  have hP : 0 < (canonicalLine E X).intersectionNumber d P := by
    rw [intersectionNumber_comm,intersectionNumber_pullback_of_degree hp b,intersectionNumber_comm]
    exact mul_pos hA hf
  have h₀ : P.intersectionNumber d P = 0 := by
    rw [intersectionNumber_pullback_of_degree hp b,intersectionNumber_comm,
      intersectionNumber_pullback_of_degree hp b,
      show F.intersectionNumber d F = 0 from fiber_line_square_zero hp hs b d]
    simp
  have he := finrank_canonical_twist_lower hz ha h₀ m
  dsimp only at he
  rw [hq] at he
  have ht := finrank_dual_canonical_twist_eq_zero hz h hP m
  have hn := mul_pos (show (0 : ℤ) < 2 * m - 1 by omega) hP
  by_cases hg : 0 < finrank ℂ (P.tensor ((canonicalLine E X).power m)).sections
  · exact Or.inl hg
  exact Or.inr (exists_centered_second_excess (ht.trans_lt (by omega)))

end ComplexGeometry
