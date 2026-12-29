module

public import ComplexGeometry.Surface.Fibration.Ramification.RelativeTangent
public import ComplexGeometry.Surface.Fibration.Ramification.Contributions

/-!
# The lower bound for the relative tangent pairing
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p) (S : Set B) [Fintype S]
  [T2Space X] [CompactSpace B] [ConnectedSpace B] (d : finrank ℂ E = 2)
  (hK : (canonicalLine E X).IsNefOnCurves d)

include hK

theorem relativeTangent_pairing_ge (b : B) :
    let T := relativeTangentLine hp hs S
    (2 * (curveGenus B : ℤ) - 2) *
      (canonicalLine E X).intersectionNumber d ((line (point b)).pullback hp) ≤
      T.intersectionNumber d (T.homLine ((canonicalLine E X).power (-1 : ℤ))) := by
  dsimp only
  rw [relativeTangent_pairing hp hs S d b]
  have := verticalRamification_nonneg hp hs S d hK
  omega

theorem relativeTangent_pairing_eq_iff (b : B) (hc : ∀ b, IsConnected (p ⁻¹' {b}))
    (hk : ∀ b, (canonicalLine E X).intersectionNumber d ((line (point b)).pullback hp) ≠ 0) :
    let T := relativeTangentLine hp hs S
    T.intersectionNumber d (T.homLine ((canonicalLine E X).power (-1 : ℤ))) =
      (2 * (curveGenus B : ℤ) - 2) *
      (canonicalLine E X).intersectionNumber d ((line (point b)).pullback hp) ↔
      ∀ x, (verticalRamificationSection hp hs S).val x ≠ 0 := by
  dsimp only
  rw [relativeTangent_pairing hp hs S d b,
    ← verticalRamification_eq_zero_iff hp hs S d hK hc hk]
  omega

/-- The genus is the arithmetic genus of the entire fibre, so even
a critical or multiple fibre can be used to compute the lower bound. -/
theorem relativeTangent_pairing_ge_genera (b : B) :
    let T := relativeTangentLine hp hs S
    (2 * (curveGenus B : ℤ) - 2) * (2 * arithmeticGenus (fibreDivisorSection hp b) - 2) ≤
      T.intersectionNumber d (T.homLine ((canonicalLine E X).power (-1 : ℤ))) := by
  let D := IsCompactDivisor.of_surjective_fibre hp b hs
  rw [D.fibre_arithmeticGenus hp b d, IsCompactDivisor.degree_eq_intersectionNumber]
  exact relativeTangent_pairing_ge hp hs S d hK b

end ComplexGeometry
