module

public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberValues

/-!
# Multiplicities indexed by the distinct multiple fibers
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [Nontrivial B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] (hs : Surjective p)

/-- One entry per multiple fiber. Distinct base points with the same
multiplicity contribute separate entries. The order is immaterial. -/
def multipleFiberList : List ℕ :=
  (finite_multipleFiberValues hp hs).toFinset.toList.map (fiberMultiplicity hp hs)

theorem length_multipleFiberList :
    (multipleFiberList hp hs).length = (finite_multipleFiberValues hp hs).toFinset.card := by
  simp [multipleFiberList]

theorem mem_multipleFiberList (m : ℕ) :
    m ∈ multipleFiberList hp hs ↔
      ∃ b ∈ multipleFiberValues hp hs, fiberMultiplicity hp hs b = m := by
  simp only [multipleFiberList,List.mem_map,Finset.mem_toList,Finite.mem_toFinset]

theorem two_le_of_mem_multipleFiberList (m : ℕ) (hm : m ∈ multipleFiberList hp hs) :
    2 ≤ m := by
  obtain ⟨b,hb,rfl⟩ := (mem_multipleFiberList hp hs _).mp hm
  exact hb

theorem forall_dvd_multipleFiberList_iff (k : ℕ) :
    (∀ m ∈ multipleFiberList hp hs, m ∣ k) ↔ ∀ b, fiberMultiplicity hp hs b ∣ k := by
  constructor
  · intro h b
    by_cases hb : 1 < fiberMultiplicity hp hs b
    · exact h _ ((mem_multipleFiberList hp hs _).mpr ⟨b,hb,rfl⟩)
    · rw [le_antisymm (not_lt.mp hb) (fiberMultiplicity_pos hp hs b)]
      exact one_dvd k
  · intro h m hm
    obtain ⟨b,_,rfl⟩ := (mem_multipleFiberList hp hs _).mp hm
    exact h b

theorem sum_map_multipleFiberList {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ((multipleFiberList hp hs).map f).sum =
      ∑ b ∈ (finite_multipleFiberValues hp hs).toFinset, f (fiberMultiplicity hp hs b) := by
  rw [multipleFiberList,List.map_map,Finset.sum_map_toList]
  rfl

end ComplexGeometry
