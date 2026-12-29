module

public import ComplexGeometry.Surface.Elliptic.Vertical.PrimitiveExcess
public import ComplexGeometry.Surface.Fibration.Intersection.ZariskiLemma
public import ComplexGeometry.Surface.Elliptic.Period.FibreMultiplicity
public import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection

/-!
# The excess over each reduced fibre
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle LineCocycle.IsCompactDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p) (b : B)

abbrev fibreExcessLine : LineCocycle E X
    (↥(divisorComponents (fibreDivisorSection hp b)) → X) :=
  let D := of_surjective_fibre hp b hs
  let := D.finite.fintype
  D.excessLine

abbrev fibreExcessSection : (fibreExcessLine hp hs b).sections :=
  let D := of_surjective_fibre hp b hs
  let := D.finite.fintype
  D.excessSection

theorem compact_fibreExcessSection : IsCompactDivisor (fibreExcessSection hp hs b) := by
  let D := of_surjective_fibre hp b hs
  let := D.finite.fintype
  exact D.compact_excessSection

theorem fibreExcessSection_support (x : X) (hx : (fibreExcessSection hp hs b).val x = 0) :
    p x = b := by
  let D := of_surjective_fibre hp b hs
  let := D.finite.fintype
  exact (fibreDivisorSection_zero_iff hp b x).mp (D.excess_subset hx)

variable [T2Space X] (d : finrank ℂ E = 2)

theorem fibreExcess_square_nonpos :
    (fibreExcessLine hp hs b).intersectionNumber d (fibreExcessLine hp hs b) ≤ 0 := by
  let D := of_surjective_fibre hp b hs
  let := D.finite.fintype
  have he := D.degree_weighted_pair d D.primitiveExcess D.primitiveExcess
  rw [degree_eq_intersectionNumber] at he
  exact he.trans_le (D.fibre_nonpos hp b d _)

/-- On a connected fibre the excess can be isotropic only if it is empty. -/
theorem fibreExcessSection_ne_zero_of_square_eq_zero (hc : IsConnected (p ⁻¹' {b}))
    (hz : (fibreExcessLine hp hs b).intersectionNumber d (fibreExcessLine hp hs b) = 0)
    (x : X) : (fibreExcessSection hp hs b).val x ≠ 0 := by
  let D := of_surjective_fibre hp b hs
  let := D.finite.fintype
  have he := D.degree_weighted_pair d D.primitiveExcess D.primitiveExcess
  rw [degree_eq_intersectionNumber] at he
  obtain ⟨k,hk⟩ := (D.fibre_eq_zero_iff hp b d hc _).mp (he.symm.trans hz)
  exact D.excessSection_ne_zero_of_proportional hk x

end ComplexGeometry
