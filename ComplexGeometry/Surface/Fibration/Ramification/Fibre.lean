module

public import ComplexGeometry.Surface.Fibration.Ramification.Weight
public import ComplexGeometry.Surface.Elliptic.Vertical.FibreExcess

/-!
# The divisorial critical part of a single fibre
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

abbrev fibreRamificationLine : LineCocycle E X
    (↥(divisorComponents (fibreDivisorSection hp b)) → X) :=
  let D := of_surjective_fibre hp b hs
  let := D.finite.fintype
  D.ramificationLine

abbrev fibreRamificationSection : (fibreRamificationLine hp hs b).sections :=
  let D := of_surjective_fibre hp b hs
  let := D.finite.fintype
  D.ramificationSection

theorem compact_fibreRamificationSection :
    IsCompactDivisor (fibreRamificationSection hp hs b) := by
  let D := of_surjective_fibre hp b hs
  let := D.finite.fintype
  exact D.weightedDivisor D.ramificationWeight

theorem fibreRamificationSection_support (x : X)
    (hx : (fibreRamificationSection hp hs b).val x = 0) : p x = b := by
  let D := of_surjective_fibre hp b hs
  let := D.finite.fintype
  exact (fibreDivisorSection_zero_iff hp b x).mp (D.weighted_subset D.ramificationWeight hx)

theorem fibreRamification_coeff (x y : X) :
    let R := fibreRamificationLine hp hs b
    let P := primitiveFibreLine hp hs b
    let A := fibreExcessLine hp hs b
    R.coeff (fibreRamificationSection hp hs b).val (R.indexAt x) y =
      P.coeff (primitiveFibreSection hp hs b).val (P.indexAt x) y ^
        (fibreMultiplicity hp hs b - 1) *
      A.coeff (fibreExcessSection hp hs b).val (A.indexAt x) y := by
  let D := of_surjective_fibre hp b hs
  let := D.finite.fintype
  exact D.ramification_coeff (fibreMultiplicity_pos hp hs b) x y

variable [T2Space X] (d : finrank ℂ E = 2)

theorem fibreRamification_square_nonpos :
    (fibreRamificationLine hp hs b).intersectionNumber d (fibreRamificationLine hp hs b) ≤ 0 := by
  let D := of_surjective_fibre hp b hs
  let := D.finite.fintype
  have he := D.degree_weighted_pair d D.ramificationWeight D.ramificationWeight
  rw [degree_eq_intersectionNumber] at he
  exact he.trans_le (D.fibre_nonpos hp b d _)

end ComplexGeometry
