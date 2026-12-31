module

public import ComplexGeometry.Surface.Elliptic.Vertical.VerticalExcess

/-!
# Removing the unit from the other fibers
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p) (S : Set B) [Fintype S]

theorem verticalExcess_coeff (x y : X) :
    (verticalExcessLine hp hs S).coeff (verticalExcessSection hp hs S).val
        ((verticalExcessLine hp hs S).indexAt x) y =
      ∏ b : S, (fiberExcessLine hp hs b.val).coeff (fiberExcessSection hp hs b.val).val
        ((fiberExcessLine hp hs b.val).indexAt x) y := by
  let J := fun b : S ↦ fiberExcessLine hp hs b.val
  have h := coeff_weightedTensor J (fun b ↦ fiberExcessSection hp hs b.val) (fun _ ↦ 1)
    (fun b ↦ (J b).indexAt x) y
  simp only [pow_one] at h
  rw [show (verticalExcessSection hp hs S).val =
    (fun z ↦ ∏ b : S, (fiberExcessSection hp hs b.val).val z) from
    funext (verticalExcessSection_apply hp hs S)]
  exact h

theorem exists_unit_verticalExcess {x : X} (hx : p x ∈ S) :
    ∃ u : X → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ u x ∧ u x ≠ 0 ∧
      ∀ y, (verticalExcessLine hp hs S).coeff (verticalExcessSection hp hs S).val
          ((verticalExcessLine hp hs S).indexAt x) y =
        u y * (fiberExcessLine hp hs (p x)).coeff (fiberExcessSection hp hs (p x)).val
          ((fiberExcessLine hp hs (p x)).indexAt x) y := by
  classical
  let b : S := ⟨p x,hx⟩
  let c (j : S) := (fiberExcessLine hp hs j.val).coeff (fiberExcessSection hp hs j.val).val
    ((fiberExcessLine hp hs j.val).indexAt x)
  refine ⟨fun y ↦ ∏ j ∈ Finset.univ.erase b, c j y,?_,?_,?_⟩
  · exact ContMDiffAt.prod fun j _ ↦ (fiberExcessLine hp hs j.val).mem_sections_iff_at_index.mp
      (fiberExcessSection hp hs j.val).property x
  · refine Finset.prod_ne_zero_iff.mpr ?_
    intro j hj
    dsimp only [c]
    rw [coeff_indexAt]
    exact fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext
      (fiberExcessSection_support hp hs j.val x h).symm)
  · intro y
    rw [verticalExcess_coeff,mul_comm]
    exact (Finset.mul_prod_erase Finset.univ (fun j ↦ c j y) (Finset.mem_univ b)).symm

end ComplexGeometry
