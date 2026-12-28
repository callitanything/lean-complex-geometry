module

public import Mathlib.Topology.Separation.Hausdorff

/-!
# Discarding graphs which miss the marked point
-/

public section

open Filter Set
open scoped Topology

namespace ComplexGeometry

theorem eventually_graphs_through_point {X Y ι : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [Finite ι] {x : X} {g : ι → X → Y}
    (hg : ∀ i, ContinuousAt (g i) x) (z : Y) :
    ∀ᶠ p in 𝓝 (x, z),
      (∃ i, p.2 = g i p.1) ↔ ∃ i : {j // g j x = z}, p.2 = g i.val p.1 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hne (i : ι) : g i x ≠ z → ∀ᶠ p in 𝓝 (x, z), p.2 ≠ g i p.1 := by
    intro hi
    have ht : Tendsto (fun p : X × Y ↦ (p.2, g i p.1)) (𝓝 (x, z)) (𝓝 (z, g i x)) :=
      (continuous_snd.continuousAt.prodMk ((hg i).comp continuous_fst.continuousAt)).tendsto
    have hn : (z, g i x) ∈ (Set.diagonal Y)ᶜ := by simpa using hi.symm
    exact ht.eventually (isClosed_diagonal.isOpen_compl.mem_nhds hn)
  have hall : ∀ᶠ p in 𝓝 (x, z), ∀ i, g i x ≠ z → p.2 ≠ g i p.1 :=
    Filter.eventually_all.mpr (fun i ↦ by
      by_cases hi : g i x = z
      · exact Filter.Eventually.of_forall (fun _ h ↦ (h hi).elim)
      · exact (hne i hi).mono (fun _ h _ ↦ h))
  filter_upwards [hall] with p hp
  constructor
  · rintro ⟨i, hi⟩
    have hix : g i x = z := by
      by_contra hn
      exact hp i hn hi
    exact ⟨⟨i, hix⟩, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i.val, hi⟩

end ComplexGeometry
