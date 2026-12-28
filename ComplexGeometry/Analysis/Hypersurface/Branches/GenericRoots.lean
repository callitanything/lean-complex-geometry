module

public import ComplexGeometry.Analysis.Disc.Trace.DiscMoments
public import ComplexGeometry.Analysis.Disc.Root.DiscStability

/-!
# The generic number of distinct roots avoiding a second equation

Take the smallest eventual upper bound on the number of roots.
A single holomorphic moment determinant detects where this bound is
attained. The bound can be zero.
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open Metric
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F G : E × ℂ → ℂ} {a : E} {z c : ℂ} {r : ℝ}

/-- Distinct zeros in the disk where a second function does not vanish. -/
def discRoots (F G : E × ℂ → ℂ) (c : ℂ) (r : ℝ) (a : E) : Finset ℂ :=
  if h : IsWeierstrassDisc (fun z ↦ F (a, z)) c r then
    h.zeros.filter (fun z ↦ G (a, z) ≠ 0)
  else ∅

namespace IsWeierstrassDisc

variable (h : IsWeierstrassDisc (fun z ↦ F (a, z)) c r)
include h

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem mem_discRoots : z ∈ discRoots F G c r a ↔
    z ∈ ball c r ∧ F (a, z) = 0 ∧ G (a, z) ≠ 0 := by
  simp only [discRoots, dite_eq_left h, Finset.mem_filter]
  constructor
  · rintro ⟨hz, hg⟩
    exact ⟨h.mem_ball_of_mem_zeros hz, (h.mem_zeros.mp hz).2, hg⟩
  · rintro ⟨hz, hf, hg⟩
    exact ⟨h.mem_zeros.mpr ⟨ball_subset_closedBall hz, hf⟩, hg⟩

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem card_discRoots (G : E × ℂ → ℂ) :
    (discRoots F G c r a).card = h.countNonzero (fun z ↦ G (a, z)) := by
  simp only [discRoots, dite_eq_left h, countNonzero]

variable [FiniteDimensional ℂ E]

theorem exists_generic_count (hF : ∀ z ∈ closedBall c r, AnalyticAt ℂ F (a, z))
    (hG : ∀ z ∈ closedBall c r, AnalyticAt ℂ G (a, z)) :
    ∃ (d : ℕ) (D : E → ℂ), AnalyticAt ℂ D a ∧ (∃ᶠ b in 𝓝 a, D b ≠ 0) ∧
      ∀ᶠ b in 𝓝 a, D b ≠ 0 → (discRoots F G c r b).card = d := by
  let P : ℕ → Prop := fun n ↦ ∀ᶠ b in 𝓝 a, (discRoots F G c r b).card ≤ n
  have hex : ∃ n, P n := by
    refine ⟨h.degree, ?_⟩
    filter_upwards [h.eventually_degree_eq hF] with b hb
    obtain ⟨hb, he⟩ := hb
    rw [hb.card_discRoots]
    exact (hb.countNonzero_le_degree _).trans_eq he
  let d := Nat.find hex
  have hbound : P d := Nat.find_spec hex
  have hfreq : ∃ᶠ b in 𝓝 a, d ≤ (discRoots F G c r b).card := by
    by_contra hh
    have hlt : ∀ᶠ b in 𝓝 a, (discRoots F G c r b).card < d := by
      simpa only [not_frequently, not_le] using hh
    cases hd : d with
    | zero =>
      have hh := hlt.exists
      simp [hd] at hh
    | succ n =>
      have hp : P n := hlt.mono (fun b hb ↦ Nat.lt_succ_iff.mp (by simpa [hd] using hb))
      have hlt' : n < Nat.find hex := by
        change n < d
        rw [hd]
        exact Nat.lt_succ_self n
      have hmin := Nat.find_min hex (m := n) hlt'
      exact hmin hp
  let D : E → ℂ := fun b ↦ discMomentDet (fun z ↦ F (b, z)) (fun z ↦ G (b, z)) c r d
  have hD : AnalyticAt ℂ D a := analyticAt_discMomentDet h.pos
    (fun z hz ↦ hF z (sphere_subset_closedBall hz)) h.boundary
    (fun z hz ↦ hG z (sphere_subset_closedBall hz)) d
  have hs := h.eventually (fun _ ↦ rfl) hF
  have hG' := eventually_analytic_slices (isCompact_closedBall c r) hG
  refine ⟨d, D, hD, ?_, ?_⟩
  · apply (hfreq.and_eventually (hbound.and (hs.and hG'))).mono
    rintro b ⟨hlo, hub, hb, hg⟩
    have heq : (discRoots F G c r b).card = d := le_antisymm hub hlo
    rw [hb.card_discRoots] at heq
    change discMomentDet (fun z ↦ F (b, z)) (fun z ↦ G (b, z)) c r d ≠ 0
    rw [← heq]
    exact hb.discMomentDet_countNonzero_ne_zero hg
  · filter_upwards [hbound, hs, hG'] with b hub hb hg hDb
    apply le_antisymm hub
    rw [hb.card_discRoots]
    exact hb.le_countNonzero_of_discMomentDet_ne_zero hg hDb

end IsWeierstrassDisc

end ComplexGeometry
