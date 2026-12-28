module

public import ComplexGeometry.Fibration.Canonical.ProportionalFibre

/-!
# A fibre where the component ratios disagree

The witnesses lie on a common tube, and one realizes the minimum.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u : L.sections}
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p}
  {b : B} {q : ℚ}

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem HasFibreRatioAt.exists_unequal_ratios
    (h : HasFibreRatioAt hp u b q) (hn : ¬ HasProportionalFibreAt hp u b q) :
  ∃ (U : Opens B), b ∈ U ∧ (U : Set B) ⊆ (chartAt ℂ b).source ∧
    ∃ (t : HolomorphicFunction ℂ U), (∀ z : U, t z = curveParameter b z.val) ∧
      ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (κ : J → Type)
        (A : ∀ j, LineCocycle E (fibreTube hp.continuous U) (κ j))
        (s : ∀ j, (A j).sections) (m a : J → ℕ),
        Presents A s m (scalarSection (holomorphicPullback (contMDiff_tubeProjection hp U) t)) ∧
        Presents A s a (L.toOpen (fibreTube hp.continuous U) u) ∧
        HasTransverseArcs A s ∧ (∀ j, 0 < m j) ∧
        ∃ i j, i ≠ j ∧ (a i : ℚ) / m i = q ∧ q < (a j : ℚ) / m j := by
  classical
  rcases h with h | ⟨U, hb, hchart, t, ht, J, hJ, hne, κ, A, s, m, a,
    hT, hu, ha, hm, hq⟩
  · exact (hn (Or.inl h)).elim
  · let _ : Fintype J := hJ
    let _ : Nonempty J := hne
    have hle (j : J) : q ≤ (a j : ℚ) / m j := by
      rw [hq]
      exact Finset.inf'_le _ (Finset.mem_univ j)
    obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j ↦ (a j : ℚ) / m j)
    have hiq : (a i : ℚ) / m i = q := hmin.symm.trans hq.symm
    have hj : ∃ j, q < (a j : ℚ) / m j := by
      by_contra hnot
      apply hn
      refine Or.inr ⟨U, hb, hchart, t, ht, J, hJ, hne, κ, A, s, m, a,
        hT, hu, ha, hm, ?_⟩
      intro j
      have he : (a j : ℚ) / m j = q := le_antisymm (le_of_not_gt (not_exists.mp hnot j)) (hle j)
      exact (div_eq_iff (Nat.cast_ne_zero.mpr (hm j).ne')).mp he
    obtain ⟨j, hj⟩ := hj
    refine ⟨U, hb, hchart, t, ht, J, hJ, hne, κ, A, s, m, a,
      hT, hu, ha, hm, i, j, ?_, hiq, hj⟩
    intro hij
    subst j
    exact (lt_irrefl q) (hiq ▸ hj)

end ComplexGeometry.LineCocycle
