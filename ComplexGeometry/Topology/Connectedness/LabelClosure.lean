module

public import Mathlib.Topology.Neighborhoods
public import Mathlib.Order.Filter.Finite

/-!
# Uniform local description of the closures of the level sets
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {X J I : Type*} [TopologicalSpace X] [Finite J]
  {x : X} {R : Set X} {l : X → I} {A : J → Set X} {b : J → I}

/-- If each local branch contains points of one label densely, then the
closure of any label consists precisely of its branches near the center.
The same neighborhood works for all labels, even for infinitely many labels. -/
theorem eventually_closure_label_iff
    (hl : ∀ᶠ y in 𝓝 x, y ∈ R → ∀ᶠ z in 𝓝 y, z ∈ R → l z = l y)
    (hc : ∀ᶠ y in 𝓝 x, ∀ j, y ∉ A j → ∀ᶠ z in 𝓝 y, z ∉ A j)
    (hs : ∀ᶠ y in 𝓝 x, y ∈ R → ∃ j, y ∈ A j)
    (hd : ∀ᶠ y in 𝓝 x, ∀ j, y ∈ A j → ∃ᶠ z in 𝓝 y, z ∈ R ∧ l z = b j) :
    ∀ᶠ y in 𝓝 x, ∀ i, y ∈ closure {z ∈ R | l z = i} ↔ ∃ j, y ∈ A j ∧ b j = i := by
  classical
  filter_upwards [eventually_eventually_nhds.mpr hl, hc,
    eventually_eventually_nhds.mpr hs, eventually_eventually_nhds.mpr hd, hd] with y hly hcy hsy hdy hdy0
  have havoid : ∀ᶠ z in 𝓝 y, ∀ j, y ∉ A j → z ∉ A j := by
    apply eventually_all.mpr
    intro j
    by_cases hyj : y ∈ A j
    · exact Filter.Eventually.of_forall (fun _ h ↦ (h hyj).elim)
    · filter_upwards [hcy j hyj] with z hz _
      exact hz
  have hnear : ∀ᶠ z in 𝓝 y, z ∈ R → ∃ j, y ∈ A j ∧ l z = b j := by
    filter_upwards [hly, hsy, hdy, havoid] with z hzl hzs hzd hza hzR
    obtain ⟨j, hzj⟩ := hzs hzR
    have hyj : y ∈ A j := by
      by_contra hnot
      exact hza j hnot hzj
    have hfreq := hzd j hzj
    obtain ⟨w, ⟨hwR, hwb⟩, hwl⟩ := (hfreq.and_eventually (hzl hzR)).exists
    exact ⟨j, hyj, (hwl hwR).symm.trans hwb⟩
  intro i
  constructor
  · intro hy
    have hfreq := mem_closure_iff_frequently.mp hy
    obtain ⟨z, ⟨hzR, hzi⟩, hz⟩ := (hfreq.and_eventually hnear).exists
    obtain ⟨j, hj, hjl⟩ := hz hzR
    exact ⟨j, hj, hjl.symm.trans hzi⟩
  · rintro ⟨j, hj, rfl⟩
    apply mem_closure_iff_frequently.mpr
    exact (hdy0 j hj).mono (fun z hz ↦ hz)

end ComplexGeometry
