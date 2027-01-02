module

import ComplexGeometry.Topology.Cohomology.Rational.CupWitness
import ComplexGeometry.Surface.AlgebraicDimension.Zero.Irregularity
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Comparison.Real.SingularHolomorphic
public import ComplexGeometry.Topology.Cohomology.Rational.Cup
import ComplexGeometry.Sheaf.Period.Rational.PairIndependence

/-!
# An independent pair of rational cocycles with an explicit cup primitive
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module Singular ANNS.Integral.SimplicialCochains
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

/-- Restriction on cochains and dualizing flat base change each give
rational coordinates. Transport independence along their composite. -/
theorem exists_spanning_cocycles_of_rationalCup_zero
    (ha : algebraicDimension E X = 0)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    {v : Fin 2 → RationalCohomology X 1} (hv : LinearIndependent ℚ v)
    (hc : rationalCup X 1 1 (v 0) (v 1) = 0) :
    ∃ (z : Fin 2 → SC (G := ℚ) (singularSet X) 1) (w : Cochain (singularSet X) ℚ 1),
      let f := fun i ↦ singularToHolomorphic E X (Rat.castHom ℂ).toAddMonoidHom 1
        (ordinaryClass (TopCat.of X) ℚ 1 (z i))
      LinearIndependent ℂ f ∧ Submodule.span ℂ (range f) = ⊤ ∧
      ∀ s, differential (singularSet X) ℚ 1 w s =
        (z 0).val ((singularSet X).δ 2 s) * (z 1).val ((singularSet X).δ 0 s) := by
  obtain ⟨a,b,w,ha',hb',hw⟩ := exists_cochain_of_rationalCup_zero hc
  let z := ![a,b]
  have he (i : Fin 2) : ordinaryClass (TopCat.of X) ℚ 1 (z i) =
      rationalCochainEquiv X 1 (v i) := by
    fin_cases i
    · exact ha'
    · exact hb'
  let u := rationalCochainCoordinates X 1 ∘ v
  have hu : LinearIndependent ℚ u := hv.map' (rationalCochainCoordinates X 1).toLinearMap
    (LinearMap.ker_eq_bot.mpr (rationalCochainCoordinates X 1).injective)
  have hf : (fun i ↦ singularToHolomorphic E X (Rat.castHom ℂ).toAddMonoidHom 1
      (ordinaryClass (TopCat.of X) ℚ 1 (z i))) =
      rationalToHolomorphic E X 1 ∘ u := by
    funext i
    rw [he, ← rationalCohomologyEquiv_coordinates]
    rfl
  refine ⟨z,w,?_⟩
  dsimp only
  rw [hf]
  exact ⟨linearIndependent_pair_rationalToHolomorphic ha hu,
    span_pair_rationalToHolomorphic ha hq hu,hw⟩

end ComplexGeometry
