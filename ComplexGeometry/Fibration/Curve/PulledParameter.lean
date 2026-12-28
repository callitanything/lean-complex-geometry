module

public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.Topology.FibreBundle.LocalProduct.FibreTube

/-!
# Local parameters pulled back from a curve

The parameter germ stays nonzero at every point over the centre when
the map is open. A closed map lets a single base neighbourhood serve
for an arbitrary open containing the fibre.
-/

public section

open Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {M B : Type*} [TopologicalSpace M] [TopologicalSpace B]
  {p : M → B} {b : B} {x : M}

theorem exists_fibreTube_le (hp : Continuous p) (hc : IsClosedMap p)
    {V : Opens M} (hv : p ⁻¹' {b} ⊆ (V : Set M)) {U : Opens B} (hb : b ∈ U) :
    ∃ W : Opens B, b ∈ W ∧ W ≤ U ∧ fibreTube hp W ≤ V := by
  let T : Set B := (p '' ((V : Set M)ᶜ))ᶜ
  have hT : IsOpen T := (hc _ V.isOpen.isClosed_compl).isOpen_compl
  have hbT : b ∈ T := by
    intro h
    obtain ⟨y, hy, hpy⟩ := h
    apply hy
    apply hv
    simpa using hpy
  let W : Opens B := ⟨T ∩ U, hT.inter U.isOpen⟩
  refine ⟨W, ⟨hbT, hb⟩, ?_, ?_⟩
  · intro z hz
    exact hz.2
  · intro y hy
    change p y ∈ T ∩ U at hy
    by_contra hn
    exact hy.1 ⟨y, hn, rfl⟩

theorem eventually_eq_of_mem_finite [T1Space B] {S : Set B} (hs : S.Finite) (b : B) :
    ∀ᶠ c in 𝓝 b, c ∈ S → c = b := by
  have hclosed : IsClosed (S \ {b}) := (hs.subset sdiff_subset).isClosed
  have hb : b ∈ (S \ {b})ᶜ := by simp
  filter_upwards [hclosed.isOpen_compl.mem_nhds hb] with c hc hcs
  by_contra hcb
  apply hc
  exact ⟨hcs, by simpa using hcb⟩

theorem eventually_fibre_of_support (hp : Continuous p) {s : M → ℂ}
    (hx : p x = b) {S : Set B} (hs : ∀ᶠ c in 𝓝 b, c ∈ S → c = b)
    (hn : ∀ y, p y ∉ S → s y ≠ 0) :
    ∀ᶠ y in 𝓝 x, s y = 0 → p y = b := by
  have ht : Tendsto p (𝓝 x) (𝓝 b) := by
    rw [← hx]
    exact hp.continuousAt
  filter_upwards [ht.eventually hs] with y hy hsy
  have hmem : p y ∈ S := by
    by_contra h
    exact (hn y h) hsy
  exact hy hmem

variable [ChartedSpace ℂ B]

theorem curveParameter_comp_ne_zero (hp : Continuous p) (ho : IsOpenMap p) (hx : p x = b) :
    ¬ (curveParameter b ∘ p) =ᶠ[𝓝 x] 0 := by
  intro h
  have he : ∀ᶠ z in 𝓝 b, curveParameter b z = 0 := by
    have hm := ho.map_nhds_eq (hp.continuousAt (x := x))
    rw [hx] at hm
    rw [← hm]
    exact h
  have ht := curveOrderAt_eq_top.mpr he
  rw [curveOrderAt_curveParameter] at ht
  simp at ht

end ComplexGeometry
