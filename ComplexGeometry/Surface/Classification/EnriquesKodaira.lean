module

import ComplexGeometry.Surface.Classification.Table.Assembly
import ComplexGeometry.Surface.AlgebraicDimension.Zero.Classification
import ComplexGeometry.Surface.AlgebraicDimension.Two.KodairaDimension
public import ComplexGeometry.Surface.Classification.Table.Membership
import ComplexGeometry.Surface.Classification.Table.CommonClass
import ComplexGeometry.Surface.Kodaira.SecondaryKodaira
import ComplexGeometry.Surface.MinimalModel.Invariants
import ComplexGeometry.Surface.MinimalModel.Reduction
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
public import ComplexGeometry.Curve.Topology.CurveBetti
public import ComplexGeometry.Surface.Adjunction.AdjunctionGenus
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.MinimalModel.Sequence.PointBlowdownBetti
public import ComplexGeometry.Surface.Ruled.Rational.RationalRuling
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import ComplexGeometry.Surface.Classification.Table.NegativeBetti

/-!
# The Enriques–Kodaira classification of compact complex surfaces

The geometric alternatives describe the target of a sequence of point contractions.
The numerical tests use the original surface. The first positive pluricanonical
degree is needed only to distinguish the K3 and Enriques rows.
-/

public noncomputable section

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
  exact ten_classes_and_comparison_of_cases d
    (fun M ↦ M.minimal.classification_of_algebraicDimension_zero)
    (fun M ↦ M.classification_of_algebraicDimension_two)

namespace MinimalModel

/-- Every minimal model belongs to a row of the classification table. -/
theorem exists_hasClass (M : MinimalModel E X) : ∃ c, M.HasClass c := by
  obtain ⟨c, hc, _⟩ := (enriques_kodaira_classification (X := X) M.finrank).2.1
  exact ⟨c, hc M⟩

private theorem kodaira_surface_recognition_aux (M : MinimalModel E X) :
    (IsPrimaryKodairaSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 3) ∧
    (IsSecondaryKodairaSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 1) := by
  have h := M.hasClass_iff_matches_of_exists M.exists_hasClass .kodaira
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


omit [FiniteDimensional ℂ E] in
/-- A minimal model of a compact connected Hausdorff complex surface is primary Kodaira precisely
when the original surface has Kodaira dimension zero and first Betti number three. The model and
surface are in `Type` as in the Enriques–Kodaira classification. -/
theorem isPrimaryKodairaSurface_iff (M : MinimalModel E X) :
    IsPrimaryKodairaSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 3 := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ M.finrank
  exact M.kodaira_surface_recognition_aux.1

omit [FiniteDimensional ℂ E] in
/-- A minimal model of a compact connected Hausdorff complex surface is secondary Kodaira precisely
when the original surface has Kodaira dimension zero and first Betti number one. The model and
surface are in `Type` as in the Enriques–Kodaira classification. -/
theorem isSecondaryKodairaSurface_iff (M : MinimalModel E X) :
    IsSecondaryKodairaSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 1 := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ M.finrank
  exact M.kodaira_surface_recognition_aux.2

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
