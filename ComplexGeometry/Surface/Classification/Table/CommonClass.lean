module

public import ComplexGeometry.Surface.Classification.Table.Membership
public import ComplexGeometry.Surface.MinimalModel.Existence

/-!
# A single class for all minimal models
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

theorem MinimalModel.existsUnique_hasClass_of_exists (M : MinimalModel E X) (he : ∃ c, M.HasClass c) :
    ∃! c, M.HasClass c := by
  obtain ⟨c,hc⟩ := he
  exact ⟨c,hc,fun _ h ↦ M.class_unique M h hc⟩

theorem MinimalModel.hasClass_iff_of_exists (M N : MinimalModel E X)
    (hM : ∃ c, M.HasClass c) (hN : ∃ c, N.HasClass c) (c : SurfaceClass) :
    M.HasClass c ↔ N.HasClass c :=
  (M.hasClass_iff_matches_of_exists hM c).trans (N.hasClass_iff_matches_of_exists hN c).symm

/-- A common class and its numerical recognition, independent of
uniqueness of the minimal surface up to biholomorphism. -/
theorem ten_classes_of_membership (d : finrank ℂ E = 2)
    (he : ∀ M : MinimalModel E X, ∃ c, M.HasClass c) :
    (∃ M : MinimalModel E X, ∃ c, M.HasClass c) ∧
      (∃! c : SurfaceClass, ∀ M : MinimalModel E X, M.HasClass c) ∧
      (∀ M : MinimalModel E X, ∀ c : SurfaceClass,
        M.HasClass c ↔ c.Matches (kodairaDimension E X) (firstBettiNumber X)
          (firstPluricanonicalDegree E X)) := by
  obtain ⟨M⟩ := nonempty_minimalModel (X := X) d
  obtain ⟨c,hc⟩ := he M
  exact ⟨⟨M,c,hc⟩,
    ⟨c,fun N ↦ (M.hasClass_iff_of_exists N (he M) (he N) c).mp hc,
      fun c' h ↦ M.class_unique M (h M) hc⟩,
    fun N ↦ N.hasClass_iff_matches_of_exists (he N)⟩

end ComplexGeometry
