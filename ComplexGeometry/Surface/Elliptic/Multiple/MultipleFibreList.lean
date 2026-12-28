module

public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFibreValues

/-!
# Multiplicities indexed by the distinct multiple fibres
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

/-- One entry per multiple fibre. Distinct base points with the same
multiplicity contribute separate entries. The order is immaterial. -/
def multipleFibreList : List ℕ :=
  (finite_multipleFibreValues hp hs).toFinset.toList.map (fibreMultiplicity hp hs)

theorem length_multipleFibreList :
    (multipleFibreList hp hs).length = (finite_multipleFibreValues hp hs).toFinset.card := by
  simp [multipleFibreList]

theorem mem_multipleFibreList (m : ℕ) :
    m ∈ multipleFibreList hp hs ↔
      ∃ b ∈ multipleFibreValues hp hs, fibreMultiplicity hp hs b = m := by
  simp only [multipleFibreList,List.mem_map,Finset.mem_toList,Finite.mem_toFinset]

theorem two_le_of_mem_multipleFibreList (m : ℕ) (hm : m ∈ multipleFibreList hp hs) :
    2 ≤ m := by
  obtain ⟨b,hb,rfl⟩ := (mem_multipleFibreList hp hs _).mp hm
  exact hb

theorem forall_dvd_multipleFibreList_iff (k : ℕ) :
    (∀ m ∈ multipleFibreList hp hs, m ∣ k) ↔ ∀ b, fibreMultiplicity hp hs b ∣ k := by
  constructor
  · intro h b
    by_cases hb : 1 < fibreMultiplicity hp hs b
    · exact h _ ((mem_multipleFibreList hp hs _).mpr ⟨b,hb,rfl⟩)
    · rw [le_antisymm (not_lt.mp hb) (fibreMultiplicity_pos hp hs b)]
      exact one_dvd k
  · intro h m hm
    obtain ⟨b,_,rfl⟩ := (mem_multipleFibreList hp hs _).mp hm
    exact h b

theorem sum_map_multipleFibreList {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ((multipleFibreList hp hs).map f).sum =
      ∑ b ∈ (finite_multipleFibreValues hp hs).toFinset, f (fibreMultiplicity hp hs b) := by
  rw [multipleFibreList,List.map_map,Finset.sum_map_toList]
  rfl

end ComplexGeometry
