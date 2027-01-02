module

public import ComplexGeometry.Surface.Classification.Table.Numbers
import ComplexGeometry.Surface.Classification.Table.NegativeBetti
import ComplexGeometry.Surface.Classification.ClassDimensions
public import ComplexGeometry.Surface.Classification.GeneralType
import ComplexGeometry.Surface.MinimalModel.CanonicalOrder
import ComplexGeometry.Surface.MinimalModel.Reduction
import ComplexGeometry.Torus.FirstBetti
public import ComplexGeometry.Manifold.Canonical.Ring.PlurigenusPeriod
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.Classification.Table.Negative
public import ComplexGeometry.Surface.Kodaira.Basic
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Surface.AlgebraicDimension.One.Recognition
import ComplexGeometry.Surface.Kodaira.Order
import ComplexGeometry.Surface.Kodaira.SecondaryKodaira
import ComplexGeometry.Surface.MinimalModel.Invariants

/-!
# Geometric membership and disjointness for every choice of minimal model
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.MinimalModel

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  (M : MinimalModel E X)

/-- Membership of the minimal model in a row of Table 10. Rationality
is expressed by the two projections of a common modification. A ruling
in the third row has positive base genus. -/
def HasClass (c : SurfaceClass) : Prop :=
  match c with
  | .rational => IsRationalSurface E M.Space
  | .classVII => IsClassVII E M.Space
  | .ruled => ∃ g : ℕ, 0 < g ∧ IsRuledSurface E M.Space g
  | .enriques => IsEnriquesSurface E M.Space
  | .bielliptic => IsBiellipticSurface E M.Space
  | .kodaira => IsKodairaSurface E M.Space
  | .k3 => IsK3Surface E M.Space
  | .torus => IsComplexTorus E M.Space
  | .properlyElliptic => IsProperlyEllipticSurface E M.Space
  | .generalType => IsSurfaceOfGeneralType E M.Space

variable [CompactSpace X] [ConnectedSpace X]

/-- The invariants are evaluated on the original surface. A blowup
preserves the first nonempty degree even when the canonical bundle
ceases to have finite order. -/
theorem matches_of_hasClass {c : SurfaceClass} (h : M.HasClass c) :
    c.Matches (kodairaDimension E X) (firstBettiNumber X) (firstPluricanonicalDegree E X) := by
  rw [M.kodairaDimension_eq,M.firstBettiNumber_eq]
  cases c <;> simp only [HasClass] at h
  · exact ⟨h.kodairaDimension_eq_bot,h.firstBettiNumber_eq_zero⟩
  · exact h.2
  · obtain ⟨g,hg,hr⟩ := h
    exact ⟨hr.kodairaDimension_eq_bot,hr.one_lt_firstBettiNumber hg⟩
  · exact ⟨h.kodairaDimension_eq_zero,h.2.1,
      (M.firstPluricanonicalDegree_eq_order (by rw [h.2.2]; decide)).trans h.2.2⟩
  · exact ⟨h.kodairaDimension_eq_zero,h.2.1⟩
  · exact ⟨h.kodairaDimension_eq_zero,
      h.elim (fun hp ↦ .inl hp.2.1) (fun hs ↦ .inr hs.firstBettiNumber_eq_one)⟩
  · exact ⟨h.kodairaDimension_eq_zero,h.firstBettiNumber_eq_zero,
      (M.firstPluricanonicalDegree_eq_order (by rw [h.2.1]; decide)).trans h.2.1⟩
  · exact ⟨h.kodairaDimension_eq_zero,h.firstBettiNumber_surface M.finrank⟩
  · exact h.2
  · exact h.2

/-- Disjointness also holds when the two minimal models have different
target spaces. No isomorphism of the targets is used. -/
theorem class_unique (N : MinimalModel E X) {c c' : SurfaceClass}
    (h : M.HasClass c) (h' : N.HasClass c') : c = c' :=
  (M.matches_of_hasClass h).unique (N.matches_of_hasClass h')

theorem hasClass_iff_matches_of_exists (he : ∃ c, M.HasClass c) (c : SurfaceClass) :
    M.HasClass c ↔ c.Matches (kodairaDimension E X) (firstBettiNumber X) (firstPluricanonicalDegree E X) := by
  refine ⟨M.matches_of_hasClass,fun hm ↦ ?_⟩
  obtain ⟨a,ha⟩ := he
  exact (M.matches_of_hasClass ha).unique hm ▸ ha

end ComplexGeometry.MinimalModel
