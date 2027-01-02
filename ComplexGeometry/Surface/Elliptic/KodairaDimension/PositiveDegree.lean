module

import ComplexGeometry.Surface.Elliptic.KodairaDimension.DegreeZero
public import ComplexGeometry.Surface.Elliptic.KodairaDimension.Degree

/-!
# The integral contribution and strict positivity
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
local notation "ms" => multipleFiberList hp hs

theorem ellipticDegree_nonneg_of_two_le (h : 2 ≤ W) : 0 ≤ ellipticDegree hp hs := by
  rw [ellipticDegree_eq_sum]
  have h₁ : 0 ≤ 2 * (curveGenus B : ℚ) - 2 + (structureEulerChar E X : ℚ) := by
    exact_mod_cast (by omega : (0 : ℤ) ≤ 2 * (curveGenus B : ℤ) - 2 + structureEulerChar E X)
  refine add_nonneg h₁ (Finset.sum_nonneg ?_)
  intro b hb
  have hb' : b ∈ multipleFiberValues hp hs := by simpa only [Finite.mem_toFinset] using hb
  exact ((multipleFiberCorrection_pos_iff hp hs b).mpr hb').le

/-- Above the integral threshold the empty list at equality
is the only remaining case of degree zero. -/
theorem ellipticDegree_pos_iff_of_two_le (h : 2 ≤ W) :
    0 < ellipticDegree hp hs ↔ 2 < W ∨ (multipleFiberValues hp hs).Nonempty := by
  have hnil : ms ≠ [] ↔ (multipleFiberValues hp hs).Nonempty := by
    constructor
    · intro hh
      obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ hh
      obtain ⟨b,hb,_⟩ := (mem_multipleFiberList hp hs m).mp hm
      exact ⟨b,hb⟩
    · rintro ⟨b,hb⟩
      exact List.ne_nil_of_mem ((mem_multipleFiberList hp hs _).mpr ⟨b,hb,rfl⟩)
  have hz := ellipticDegree_eq_zero_iff_of_nonneg hp hs (by omega)
  have he : W ≠ 1 := by omega
  have hn : W ≠ 0 := by omega
  have ht : W ≠ 2 ↔ 2 < W := by omega
  rw [lt_iff_le_and_ne,and_iff_right (ellipticDegree_nonneg_of_two_le hp hs h),ne_comm,ne_eq,hz]
  simp only [he,hn,false_and,or_false,not_and_or]
  exact or_congr ht hnil

end ComplexGeometry
