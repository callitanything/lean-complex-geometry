module

public import ComplexGeometry.Surface.Classification.Table.Membership

/-!
# The two kinds of Kodaira surfaces within the sixth class
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.MinimalModel

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  (M : MinimalModel E X)

variable [CompactSpace X] [ConnectedSpace X]

theorem kodaira_surface_cases (h : M.HasClass .kodaira) :
    (IsPrimaryKodairaSurface E M.Space ∧ firstBettiNumber X = 3 ∧
      firstPluricanonicalDegree E X = 1) ∨
    (IsSecondaryKodairaSurface E M.Space ∧ firstBettiNumber X = 1 ∧
      (firstPluricanonicalDegree E X = 2 ∨ firstPluricanonicalDegree E X = 3 ∨
       firstPluricanonicalDegree E X = 4 ∨ firstPluricanonicalDegree E X = 6)) := by
  rw [M.firstBettiNumber_eq]
  change IsKodairaSurface E M.Space at h
  rcases h with hp | hs
  · exact .inl ⟨hp,hp.2.1,(M.firstPluricanonicalDegree_eq_order
      (by rw [hp.canonicalOrder_eq_one]; decide)).trans hp.canonicalOrder_eq_one⟩
  refine .inr ⟨hs,hs.firstBettiNumber_eq_one,?_⟩
  rw [M.firstPluricanonicalDegree_eq_order hs.canonicalOrder_pos]
  exact hs.canonicalOrder_cases

/-- These tests use the original surface and separate the two subrows
without a choice of covering presentation. -/
theorem kodaira_surface_recognition (he : ∃ c, M.HasClass c) :
    (IsPrimaryKodairaSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 3) ∧
    (IsSecondaryKodairaSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 1) := by
  have h := M.hasClass_iff_matches_of_exists he .kodaira
  change IsKodairaSurface E M.Space ↔ kodairaDimension E X = 0 ∧
    (firstBettiNumber X = 3 ∨ firstBettiNumber X = 1) at h
  constructor
  · refine ⟨fun hp ↦ ⟨(h.mp (.inl hp)).1,M.firstBettiNumber_eq.trans hp.2.1⟩,?_⟩
    rintro ⟨hk,hb⟩
    exact (h.mpr ⟨hk,.inl hb⟩).resolve_right fun hs ↦ by
      rw [M.firstBettiNumber_eq,hs.firstBettiNumber_eq_one] at hb
      simp at hb
  · refine ⟨fun hs ↦ ⟨(h.mp (.inr hs)).1,M.firstBettiNumber_eq.trans hs.firstBettiNumber_eq_one⟩,?_⟩
    rintro ⟨hk,hb⟩
    exact (h.mpr ⟨hk,.inr hb⟩).resolve_left fun hp ↦ by
      rw [M.firstBettiNumber_eq,hp.2.1] at hb
      simp at hb

end ComplexGeometry.MinimalModel
