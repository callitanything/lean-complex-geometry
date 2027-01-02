module

import ComplexGeometry.Fibration.VerticalDivisor.VerticalOrderZero
import ComplexGeometry.Fibration.VerticalDivisor.VerticalWeights
public import ComplexGeometry.Fibration.VerticalDivisor.VerticalOrder

/-!
# A ratio from local component data

Away from the zeros of the section no decomposition is required.
At other fibers a single pair of component presentations works
simultaneously for all powers.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p}
  {b : B} {q q' : ℚ}

/-- Ratio at one point computed on the inverse image of a coordinate neighborhood. -/
def HasFiberRatioAt (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
    (u : L.sections) (b : B) (q : ℚ) : Prop :=
  (q = 0 ∧ ∀ x, p x = b → u.val x ≠ 0) ∨
  ∃ (U : Opens B), b ∈ U ∧ (U : Set B) ⊆ (chartAt ℂ b).source ∧
    ∃ (t : HolomorphicFunction ℂ U), (∀ z : U, t z = curveParameter b z.val) ∧
      ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (κ : J → Type)
        (A : ∀ j, LineCocycle E (fiberTube hp.continuous U) (κ j))
        (s : ∀ j, (A j).sections) (m a : J → ℕ),
        Presents A s m (scalarSection (holomorphicPullback (contMDiff_tubeProjection hp U) t)) ∧
        Presents A s a (L.toOpen (fiberTube hp.continuous U) u) ∧
        HasTransverseArcs A s ∧ (∀ j, 0 < m j) ∧
        q = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (a j : ℚ) / m j)

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem HasFiberRatioAt.nonneg (h : HasFiberRatioAt hp u b q) : 0 ≤ q := by
  rcases h with ⟨rfl, _⟩ | ⟨U, hb, hchart, t, ht, J, hJ, hne, κ, A, s, m, a,
    hT, hu, ha, hm, rfl⟩
  · exact le_rfl
  · let _ : Fintype J := hJ
    let _ : Nonempty J := hne
    apply Finset.le_inf'
    intro j hj
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem HasFiberRatioAt.order (h : HasFiberRatioAt hp u b q)
    (ho : IsOpenMap p) (hc : IsClosedMap p) (hs : Surjective p) (k : ℕ) :
    HasVerticalOrderAt hp (L.powSection u k) b ⌊(k : ℚ) * q⌋₊ := by
  rcases h with ⟨rfl, hf⟩ | ⟨U, hb, hchart, t, ht, J, hJ, hne, κ, A, s, m, a,
    hT, hu, ha, hm, rfl⟩
  · simp only [mul_zero, Nat.floor_zero]
    apply hasVerticalOrderAt_zero_of_frame hp hc (hs b)
    intro x hx
    change u.val x ^ k ≠ 0
    exact pow_ne_zero k (hf x hx)
  · let _ : Fintype J := hJ
    let _ : Nonempty J := hne
    rw [← fiberFloor_eq_floor a k hm]
    exact hasVerticalOrderAt_of_presentations ho hb hchart ht hT hu ha hm k

end ComplexGeometry.LineCocycle
