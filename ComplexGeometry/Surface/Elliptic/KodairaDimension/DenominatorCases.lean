module

import ComplexGeometry.Surface.Elliptic.KodairaDimension.DegreeZero
public import ComplexGeometry.Surface.Elliptic.KodairaDimension.Degree
public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberList
import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberDenominator

/-!
# Denominators in the six cases of degree zero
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
local notation "Q" => multipleFiberCorrection hp hs
local notation "ms" => multipleFiberList hp hs

/-- The denominator agrees with the least common multiple of any
enumeration of the geometric multiplicities, including the empty list. -/
theorem commonDenominator_of_multipleFiberList {l : List ℕ} (hl : List.Perm ms l) :
    commonDenominator Q = l.toFinset.lcm id := by
  have eq (k : ℕ) : commonDenominator Q ∣ k ↔ l.toFinset.lcm id ∣ k := by
    rw [commonDenominator_multipleFiberCorrection_dvd_iff,← forall_dvd_multipleFiberList_iff,
      Finset.lcm_dvd_iff]
    simp only [List.mem_toFinset,id_eq,hl.mem_iff]
  exact Nat.dvd_antisymm ((eq _).mpr dvd_rfl) ((eq _).mp dvd_rfl)

/-- The largest denominator in degree zero is six, even though
the least common multiple over all six cases is twelve. -/
theorem commonDenominator_cases_of_ellipticDegree_zero (h : 0 ≤ W)
    (hz : ellipticDegree hp hs = 0) :
    (W = 2 ∧ ms = [] ∧ commonDenominator Q = 1) ∨
    (W = 1 ∧ ms = [2, 2] ∧ commonDenominator Q = 2) ∨
    (W = 0 ∧ ((ms = [2,2,2,2] ∧ commonDenominator Q = 2) ∨
      (List.Perm ms [2, 3, 6] ∧ commonDenominator Q = 6) ∨
      (List.Perm ms [2, 4, 4] ∧ commonDenominator Q = 4) ∨
      (ms = [3, 3, 3] ∧ commonDenominator Q = 3))) := by
  have hnum {l : List ℕ} (hl : List.Perm ms l) :=
    commonDenominator_of_multipleFiberList hp hs hl
  rcases (ellipticDegree_eq_zero_iff_of_nonneg hp hs h).mp hz with
    ⟨hw,hl⟩|⟨hw,hl⟩|⟨hw,hl⟩
  · exact .inl ⟨hw,hl,(hnum (List.Perm.of_eq hl)).trans (by decide)⟩
  · exact .inr (.inl ⟨hw,hl,(hnum (List.Perm.of_eq hl)).trans (by decide)⟩)
  refine .inr (.inr ⟨hw,?_⟩)
  rcases hl with hl|hl|hl|hl
  · exact .inl ⟨hl,(hnum (List.Perm.of_eq hl)).trans (by decide)⟩
  · exact .inr (.inl ⟨hl,(hnum hl).trans (by decide)⟩)
  · exact .inr (.inr (.inl ⟨hl,(hnum hl).trans (by decide)⟩))
  · exact .inr (.inr (.inr ⟨hl,(hnum (List.Perm.of_eq hl)).trans (by decide)⟩))

end ComplexGeometry
