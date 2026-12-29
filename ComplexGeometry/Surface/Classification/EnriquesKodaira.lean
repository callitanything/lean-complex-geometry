module

public import ComplexGeometry.Surface.Classification.Table.Assembly
public import ComplexGeometry.Surface.Classification.Table.KodairaSurfaces
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.Classification
public import ComplexGeometry.Surface.AlgebraicDimension.Two.KodairaDimension
public import ComplexGeometry.LineBundle.Cohomology.SerreDuality

/-!
# The Enriques–Kodaira classification of compact complex surfaces

The geometric alternatives describe the target of a sequence of point contractions.
The numerical tests use the original surface. The first positive pluricanonical
degree is needed only to distinguish the K3 and Enriques rows.
-/

@[expose] public noncomputable section

open Module
open scoped ContDiff Manifold

namespace ComplexGeometry

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- Theorem VI.1.1 and the numerical recognition of the ten classes in Table 10
of Barth, Hulek, Peters and Van de Ven. A compact connected Hausdorff complex
surface has a minimal model. All its minimal models have the same class.
Outside the rational and positive-genus ruled rows there is also a unique
biholomorphism compatible with the contraction maps. -/
theorem enriques_kodaira_classification (d : finrank ℂ E = 2) :
    (∃ M : MinimalModel E X, ∃ c, M.HasClass c) ∧
      (∃! c : SurfaceClass, ∀ M : MinimalModel E X, M.HasClass c) ∧
      (∀ M : MinimalModel E X, ∀ c : SurfaceClass,
        M.HasClass c ↔ c.Matches (kodairaDimension E X) (firstBettiNumber X)
          (firstPluricanonicalDegree E X)) ∧
      (∀ (M N : MinimalModel E X) (c : SurfaceClass), M.HasClass c →
        c ≠ .rational → c ≠ .ruled →
        M.steps = N.steps ∧ ∃! φ : M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ N.Space,
          ∀ x, φ (M.projection x) = N.projection x) := by
  refine ten_classes_and_comparison_of_cases d
    (fun M ↦ M.minimal.classification_of_algebraicDimension_zero)
    (fun M ↦ M.classification_of_algebraicDimension_two) ?_
  intro M L
  rw [← d]
  exact L.finrank_top_cohomology.le

namespace MinimalModel

/-- Every minimal model belongs to a row of the classification table. -/
theorem exists_hasClass (M : MinimalModel E X) : ∃ c, M.HasClass c := by
  obtain ⟨c, hc, _⟩ := (enriques_kodaira_classification (X := X) M.finrank).2.1
  exact ⟨c, hc M⟩

/-- Each minimal model belongs to exactly one of the ten classes. -/
theorem existsUnique_hasClass (M : MinimalModel E X) : ∃! c, M.HasClass c :=
  M.existsUnique_hasClass_of_exists M.exists_hasClass

/-- The class is independent of the choice of minimal model. -/
theorem hasClass_iff (M N : MinimalModel E X) (c : SurfaceClass) :
    M.HasClass c ↔ N.HasClass c :=
  M.hasClass_iff_of_exists N M.exists_hasClass N.exists_hasClass c

/-- Recognize the geometric class using invariants of the original surface. -/
theorem hasClass_iff_matches (M : MinimalModel E X) (c : SurfaceClass) :
    M.HasClass c ↔ c.Matches (kodairaDimension E X) (firstBettiNumber X)
      (firstPluricanonicalDegree E X) :=
  (enriques_kodaira_classification (X := X) M.finrank).2.2.1 M c

/-- Compare the minimal models in the eight rows where the target is unique. -/
theorem comparison_of_hasClass (M N : MinimalModel E X) {c : SurfaceClass} (h : M.HasClass c)
    (hr : c ≠ .rational) (hu : c ≠ .ruled) :
    M.steps = N.steps ∧ ∃! φ : M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ N.Space,
      ∀ x, φ (M.projection x) = N.projection x :=
  (enriques_kodaira_classification (X := X) M.finrank).2.2.2 M N c h hr hu

end MinimalModel

end ComplexGeometry
