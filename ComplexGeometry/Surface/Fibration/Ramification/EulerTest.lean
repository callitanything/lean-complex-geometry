module

import ComplexGeometry.Surface.Fibration.Ramification.FiniteZeros
import ComplexGeometry.Surface.Fibration.Ramification.PairingBound
import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Fibration.Intersection.FiberNumericalClass

/-!
# The relative tangent map and the Euler estimate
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
  [Nontrivial B] (hs : Surjective p)
  [T2Space X] [CompactSpace B] [ConnectedSpace B] (d : finrank ℂ E = 2)
  (hK : (canonicalLine E X).IsNefOnCurves d)

include hs hK in
/-- The pairing gives the product of the two signed Euler numbers as
a lower bound. The equality test needs connected fibers of arithmetic
genus different from one. -/
theorem exists_relativeTangent_euler_test (b : B) :
    ∃ (ι : Type) (L : LineCocycle E X ι) (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y),
      (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      {x | V x = 0}.Finite ∧
      (2 * (curveGenus B : ℤ) - 2) * (2 * arithmeticGenus (fiberDivisorSection hp b) - 2) ≤
        L.intersectionNumber d (L.homLine ((canonicalLine E X).power (-1 : ℤ))) ∧
      ((∀ b, IsConnected (p ⁻¹' {b})) →
        arithmeticGenus (fiberDivisorSection hp b) ≠ 1 →
        ((∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) ↔
          L.intersectionNumber d (L.homLine ((canonicalLine E X).power (-1 : ℤ))) =
            (2 * (curveGenus B : ℤ) - 2) * (2 * arithmeticGenus (fiberDivisorSection hp b) - 2) ∧
          ∀ x, V x ≠ 0)) := by
  let S := p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)}
  let : Fintype S := (finite_criticalValues_curve hp hp.continuous.isProperMap.isClosedMap).fintype
  obtain ⟨V,hV,hfin,he,_⟩ := exists_relativeTangent_finite_zeros hp hs S rfl d
  refine ⟨_, relativeTangentLine hp hs S, V, hV, hfin,
    relativeTangent_pairing_ge_genera hp hs S d hK b, ?_⟩
  intro hc hg
  let D := IsCompactDivisor.of_surjective_fiber hp b hs
  have hk (c : B) : (canonicalLine E X).intersectionNumber d ((line (point c)).pullback hp) ≠ 0 := by
    let H := IsCompactDivisor.of_surjective_fiber hp c hs
    rw [← H.degree_eq_intersectionNumber, ← D.degree_fiber_eq hp b d c H,
      ← D.fiber_arithmeticGenus hp b d]
    omega
  have ht := relativeTangent_pairing_eq_iff hp hs S d hK b hc hk
  dsimp only at ht
  rw [D.fiber_arithmeticGenus hp b d, D.degree_eq_intersectionNumber, ht]
  simp only [he, forall_and]

end ComplexGeometry
