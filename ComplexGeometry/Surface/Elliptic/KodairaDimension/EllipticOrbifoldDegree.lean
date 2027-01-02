module

public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberList
public import ComplexGeometry.Surface.Elliptic.KodairaDimension.Degree
public import ComplexGeometry.Surface.Elliptic.KodairaDimension.OrbifoldDegree
import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberDenominator

/-!
# Numerical degrees from the geometric list of multiple fibers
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

/-- Specialization of the numerical degree to the actual multiple
fibers. The equality with a natural number is an explicit hypothesis. -/
theorem ellipticDegree_eq_orbifoldDegree {b : ℕ} (h : (b : ℤ) = W) :
    ellipticDegree hp hs = orbifoldDegree b ms := by
  rw [ellipticDegree_eq_sum,orbifoldDegree,sum_map_multipleFiberList]
  simp only [one_div]
  congr 1
  have he := congrArg (Int.cast (R := ℚ)) h
  push_cast at he
  rw [he]
  ring

theorem roundedDegree_eq_roundedOrbifoldDegree {b : ℕ} (h : (b : ℤ) = W) (k : ℕ) :
    roundedDegree Q D k = roundedOrbifoldDegree b ms k := by
  rw [roundedDegree,roundedOrbifoldDegree,multipleFiberCorrection_toFinset,
    sum_map_multipleFiberList,h]
  simp only [one_div,multipleFiberCorrection_apply]
  congr 2
  ring

theorem ellipticDegree_eq_orbifoldDegree_toNat (h : 0 ≤ W) :
    ellipticDegree hp hs = orbifoldDegree (W).toNat ms :=
  ellipticDegree_eq_orbifoldDegree hp hs (Int.toNat_of_nonneg h)

theorem roundedDegree_eq_roundedOrbifoldDegree_toNat (h : 0 ≤ W) (k : ℕ) :
    roundedDegree Q D k = roundedOrbifoldDegree (W).toNat ms k :=
  roundedDegree_eq_roundedOrbifoldDegree hp hs (Int.toNat_of_nonneg h) k

end ComplexGeometry
