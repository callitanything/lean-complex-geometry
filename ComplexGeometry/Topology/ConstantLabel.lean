module

public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Fintype.EquivFin

/-!
# Reducing a locally constant label to binary partitions

Countable generation rules out a nonprincipal ultrafilter on the target.
There is no finiteness assumption on the set of labels.
-/

public section

open Filter Function Set

namespace ComplexGeometry

/-- A function that eventually decides every binary partition has a single
eventual value on a nontrivial filter with a countable basis. -/
theorem exists_eventually_constant_of_partitions {X I : Type*} {l : Filter X}
    [l.NeBot] [l.IsCountablyGenerated] (f : X → I)
    (h : ∀ U : Set I, (∀ᶠ x in l, f x ∈ U) ∨ (∀ᶠ x in l, f x ∉ U)) :
    ∃ i : I, ∀ᶠ x in l, f x = i := by
  classical
  by_contra hn
  have hne (i : I) : ∀ᶠ x in l, f x ≠ i := by
    rcases h {i} with hi | hi
    · exact (hn ⟨i, by simpa only [Set.mem_singleton_iff] using hi⟩).elim
    · simpa only [Set.mem_singleton_iff] using hi
  obtain ⟨u, hu⟩ := Filter.exists_seq_tendsto l
  let g : ℕ → I := fun n ↦ f (u n)
  have hinf : (Set.range g).Infinite := by
    intro hfin
    have hh : ∀ᶠ n in atTop, ∀ i ∈ Set.range g, g n ≠ i := by
      apply hfin.eventually_all.mpr
      intro i _
      exact hu.eventually (hne i)
    obtain ⟨n, hn⟩ := hh.exists
    exact hn (g n) ⟨n, rfl⟩ rfl
  let : Infinite (Set.range g) := Set.infinite_coe_iff.mpr hinf
  let e := Infinite.natEmbedding (Set.range g)
  choose k hk using fun n : ℕ ↦ (e n).property
  have he : Injective (fun n : ℕ ↦ (e n).val) := by
    intro m n hmn
    exact e.injective (Subtype.ext hmn)
  have hk_inj : Injective k := by
    intro m n hmn
    apply he
    change (e m).val = (e n).val
    rw [← hk m, ← hk n, hmn]
  have hkt : Tendsto k atTop atTop := hk_inj.nat_tendsto_atTop
  have htwo : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n ↦ by simp only [id_eq]; omega) tendsto_id
  have hodd : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n ↦ by simp only [id_eq]; omega) tendsto_id
  let U : Set I := Set.range (fun n : ℕ ↦ (e (2 * n)).val)
  have heven (n : ℕ) : g (k (2 * n)) ∈ U := by
    rw [hk]
    exact ⟨n, rfl⟩
  have hodd' (n : ℕ) : g (k (2 * n + 1)) ∉ U := by
    rw [hk]
    rintro ⟨m, hm⟩
    have hh : 2 * m = 2 * n + 1 := he hm
    omega
  rcases h U with hU | hU
  · have hh := (hu.comp (hkt.comp hodd)).eventually hU
    obtain ⟨n, hn⟩ := hh.exists
    exact hodd' n hn
  · have hh := (hu.comp (hkt.comp htwo)).eventually hU
    obtain ⟨n, hn⟩ := hh.exists
    exact hn (heven n)

end ComplexGeometry
