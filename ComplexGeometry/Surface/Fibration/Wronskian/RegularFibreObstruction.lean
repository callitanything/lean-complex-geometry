module

public import ComplexGeometry.Surface.Fibration.Wronskian.CohomologyGrowth
public import ComplexGeometry.Surface.AlgebraicDimension.CanonicalZeroCase

/-!
# The cohomological obstruction from one connected regular fibre
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CurveDivisor

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
  (ha : algebraicDimension E M = 2)
  (h : (canonicalLine E M).IsNefOnCurves d)
  (hk : kodairaDimension E M = ⊥)
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [Nontrivial B] {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hs : Surjective p) (b : B)

include ha h hk hp hs in
theorem exists_excess_of_high_genus_regular_fibre
    (hg : 2 ≤ curveGenus B) (hr : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : IsConnected (p ⁻¹' {b})) :
    ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases canonical_zero_case_or_excess ha h hk with ⟨hz,_⟩ | he
  · let m := finrank ℂ (holomorphicCohomology E M 1) + 2
    have he := second_canonical_add_fibre_pos ha h hk hp hs b hz hg hr hc (m := m) le_rfl
    have hl := finrank_dual_canonical_twist_eq_zero hz h
      (canonical_intersection_fibre_pos_of_nef_of_bot ha h hk hp hs b) (m : ℤ)
    exact exists_centered_second_excess (hl.trans_lt he)
  exact he

end ComplexGeometry
