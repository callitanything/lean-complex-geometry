module

public import ComplexGeometry.Divisor.Weight.WeightedTensor
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# A distinguished factor in a weighted product of sections
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E X J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [Fintype J] {ι : J → Type*}
  (L : ∀ j, LineCocycle E X (ι j)) (s : ∀ j, (L j).sections) (m : J → ℕ)

/-- At a point outside the supports of the other sections with positive
weight, their product is a unit in the preferred frame. -/
theorem exists_unit_weightedSection {x : X} (i : J)
    (h : ∀ j, j ≠ i → 0 < m j → (s j).val x ≠ 0) :
    let A := weightedTensor L m
    ∃ u : X → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ u x ∧ u x ≠ 0 ∧
      ∀ y, A.coeff (weightedSection L s m).val (A.indexAt x) y =
        u y * (L i).coeff (s i).val ((L i).indexAt x) y ^ m i := by
  classical
  let c (j : J) (y : X) := (L j).coeff (s j).val ((L j).indexAt x) y ^ m j
  refine ⟨fun y ↦ ∏ j ∈ Finset.univ.erase i, c j y,?_,?_,?_⟩
  · exact ContMDiffAt.prod fun j _ ↦
      (((L j).mem_sections_iff_at_index.mp (s j).property x).pow _)
  · refine Finset.prod_ne_zero_iff.mpr ?_
    intro j hj
    dsimp only [c]
    rw [coeff_indexAt]
    rcases Nat.eq_zero_or_pos (m j) with h0 | hp
    · rw [h0,pow_zero]
      exact one_ne_zero
    exact pow_ne_zero _ (h j (Finset.mem_erase.mp hj).1 hp)
  · intro y
    rw [mul_comm]
    exact (coeff_weightedTensor L s m (fun j ↦ (L j).indexAt x) y).trans
      (Finset.mul_prod_erase Finset.univ (fun j ↦ c j y) (Finset.mem_univ i)).symm

end ComplexGeometry.LineCocycle
