module

public import ComplexGeometry.Fibration.Evaluation.Ratio.FibreRatio

/-!
# A common ratio on every component of a fibre
-/

@[expose]
public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p}
  {b : B} {q q' : ℚ}

/-- A frame on this fibre, or a component presentation with a single ratio. -/
def HasProportionalFibreAt (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
    (u : L.sections) (b : B) (q : ℚ) : Prop :=
  (q = 0 ∧ ∀ x, p x = b → u.val x ≠ 0) ∨
  ∃ (U : Opens B), b ∈ U ∧ (U : Set B) ⊆ (chartAt ℂ b).source ∧
    ∃ (t : HolomorphicFunction ℂ U), (∀ z : U, t z = curveParameter b z.val) ∧
      ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (κ : J → Type)
        (A : ∀ j, LineCocycle E (fibreTube hp.continuous U) (κ j))
        (s : ∀ j, (A j).sections) (m a : J → ℕ),
        Presents A s m (scalarSection (holomorphicPullback (contMDiff_tubeProjection hp U) t)) ∧
        Presents A s a (L.toOpen (fibreTube hp.continuous U) u) ∧
        HasTransverseArcs A s ∧ (∀ j, 0 < m j) ∧
        ∀ j, (a j : ℚ) = q * m j

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem HasProportionalFibreAt.hasFibreRatioAt
    (h : HasProportionalFibreAt hp u b q) : HasFibreRatioAt hp u b q := by
  rcases h with h | ⟨U, hb, hchart, t, ht, J, hJ, hne, κ, A, s, m, a,
    hT, hu, ha, hm, hq⟩
  · exact Or.inl h
  · let _ : Fintype J := hJ
    let _ : Nonempty J := hne
    refine Or.inr ⟨U, hb, hchart, t, ht, J, hJ, hne, κ, A, s, m, a,
      hT, hu, ha, hm, ?_⟩
    obtain ⟨j, hj, hjq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j ↦ (a j : ℚ) / m j)
    rw [hjq, hq j]
    exact (mul_div_cancel_right₀ q (Nat.cast_ne_zero.mpr (hm j).ne')).symm

end ComplexGeometry.LineCocycle
