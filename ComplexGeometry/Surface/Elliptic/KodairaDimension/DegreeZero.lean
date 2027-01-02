module

import ComplexGeometry.Surface.Elliptic.KodairaDimension.EllipticOrbifoldDegree
import ComplexGeometry.Surface.Elliptic.KodairaDimension.OrbifoldZero
public import ComplexGeometry.Surface.Elliptic.KodairaDimension.Degree
public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberList
import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberDenominator

/-!
# The six degree zero cases and the sign test in degree twelve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [Nontrivial B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] (hs : Surjective p)

local notation "W" => 2 * (curveGenus B : ℤ) + structureEulerChar E X
local notation "D" => 2 * (curveGenus B : ℤ) - 2 + structureEulerChar E X
local notation "Q" => multipleFiberCorrection hp hs
local notation "ms" => multipleFiberList hp hs

/-- The six degree-zero cases. The sign condition is on the *sum*
of twice the base genus and the holomorphic Euler characteristic. -/
theorem ellipticDegree_eq_zero_iff_of_nonneg (h : 0 ≤ W) :
    ellipticDegree hp hs = 0 ↔
      (W = 2 ∧ ms = []) ∨ (W = 1 ∧ ms = [2, 2]) ∨
      (W = 0 ∧ (ms = [2,2,2,2] ∨ List.Perm ms [2, 3, 6] ∨
        List.Perm ms [2, 4, 4] ∨ ms = [3, 3, 3])) := by
  rw [ellipticDegree_eq_orbifoldDegree_toNat hp hs h,
    orbifoldDegree_eq_zero_iff (two_le_of_mem_multipleFiberList hp hs)]
  have he (n : ℕ) : (W).toNat = n ↔ W = (n : ℤ) := by omega
  simp only [he,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]

theorem commonDenominator_dvd_twelve_of_ellipticDegree_zero
    (h : 0 ≤ W) (hz : ellipticDegree hp hs = 0) : commonDenominator Q ∣ 12 := by
  rw [ellipticDegree_eq_orbifoldDegree_toNat hp hs h] at hz
  rw [commonDenominator_multipleFiberCorrection_dvd_iff,← forall_dvd_multipleFiberList_iff]
  exact dvd_twelve_of_orbifoldDegree_eq_zero (two_le_of_mem_multipleFiberList hp hs) hz

theorem roundedDegree_twelve_neg_iff_elliptic (h : 0 ≤ W) :
    roundedDegree Q D 12 < 0 ↔ ellipticDegree hp hs < 0 := by
  rw [ellipticDegree_eq_orbifoldDegree_toNat hp hs h,
    roundedDegree_eq_roundedOrbifoldDegree_toNat hp hs h]
  exact roundedOrbifoldDegree_twelve_neg_iff (two_le_of_mem_multipleFiberList hp hs)

end ComplexGeometry
