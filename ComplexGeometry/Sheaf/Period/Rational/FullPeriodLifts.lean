module

import ComplexGeometry.Sheaf.Period.Rational.LocalPeriods
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Sheaf.Cohomology.DegreeOne.FirstCechRepresentative

/-!
# Full systems of local holomorphic period lifts
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open ANNS.ChapterII Module

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [FiniteDimensional ℂ E] [CompactSpace X] [PreconnectedSpace X] [T2Space X]

/-- Local holomorphic lifts with lattice differences which separate all real
linear functionals. The conclusion involves no cohomology representatives. -/
theorem exists_full_period_lifts {q : ℕ}
    (hq : finrank ℂ (holomorphicCohomology E X 1) = q)
    (hb : ((2 * q : ℕ) : ℕ∞) ≤ firstBettiNumber X) :
    ∃ (b : Basis (Fin (2 * q)) ℝ (Fin q → ℂ)) (U : X → Opens X)
        (g : X → X → Fin q → ℂ), (∀ i, i ∈ U i) ∧
      (∀ i j x, x ∈ U i → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ g i y j) x) ∧
      (∀ i k x, x ∈ U i → x ∈ U k → g k x - g i x ∈ Submodule.span ℤ (range b)) ∧
      ∀ f : (Fin q → ℂ) →ₗ[ℝ] ℝ, (∀ i x, x ∈ U i →
        ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ (f (g i y) : ℂ)) x) → f = 0 := by
  obtain ⟨b,u,hb,hs⟩ := exists_full_period_class hq hb
  obtain ⟨U,hU,hu,z,hz,hzu⟩ :=
    exists_centered_cech_one (GX (TopCat.of X) (Fin (2 * q) → ℤ)) u
  subst u
  obtain ⟨g,hg,he⟩ := exists_period_lifts_of_coordinates b hu z hz hb
  refine ⟨b,U,g,hU,hg,fun i k x hi hk ↦ ?_,fun f hf ↦ hs f ?_⟩
  · rw [← he i k x hi hk]
    exact periodColumns_mem b _
  · exact constantHolomorphicClass_eq_zero_of_period_lifts b hu z hz he f hf

end ComplexGeometry
