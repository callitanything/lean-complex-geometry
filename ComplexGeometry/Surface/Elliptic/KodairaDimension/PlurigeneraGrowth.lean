module

public import ComplexGeometry.Fibration.Evaluation.Rounding.SectionGrowth
public import ComplexGeometry.Surface.Elliptic.Canonical.FibrationFormula
public import ComplexGeometry.Surface.Elliptic.KodairaDimension.KodairaCriteria
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Elliptic.KodairaDimension.Degree
import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLineDegree

/-!
# Plurigenera in all large degrees of a relatively minimal elliptic surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} (h : IsEllipticFibration E p) (hm : IsRelativelyMinimal E p)

include hm

theorem kodairaDimension_eq_one_iff_pos :
    kodairaDimension E X = 1 ↔ 0 < ellipticDegree h.holomorphic h.surjective := by
  obtain ⟨e,c,hd,hc,hg⟩ := h.exists_regularFiber
  exact kodairaDimension_eq_one_iff_elliptic h.holomorphic e c hd hc hg hm h.surjective

/-- The genus term and all multiple-fiber corrections are retained.
The increment over one common denominator is the cleared degree. -/
theorem eventually_plurigenus_of_pos
    (hp : 0 < ellipticDegree h.holomorphic h.surjective) :
    let Q := multipleFiberCorrection h.holomorphic h.surjective
    let d := 2 * (curveGenus B : ℤ) - 2 + structureEulerChar E X
    let N := commonDenominator Q
    ∀ᶠ n : ℕ in atTop, (plurigenus E X n : ℤ) =
      roundedDegree Q d n + 1 - curveGenus B ∧ 0 < plurigenus E X n ∧
      (plurigenus E X (n + N) : ℤ) = plurigenus E X n + roundedDegree Q d N := by
  obtain ⟨R, _, _, hd, _, hP⟩ := h.exists_canonical_formula hm
  dsimp only at hd hP ⊢
  let Q := multipleFiberCorrection h.holomorphic h.surjective
  let A := R.homLine (canonicalLine ℂ B)
  have hp' : 0 < rationalDegree Q A.degree := by rw [show A.degree = _ from hd]; exact hp
  filter_upwards [eventually_finrank_roundedLine A Q hp',
    eventually_finrank_roundedLine_add A Q hp'] with n hn ha
  rw [clearedLine, degree_roundedLine] at ha
  rw [hP, hP, ← hd]
  exact ⟨hn.1, hn.2, ha⟩

include h in
theorem eventually_plurigenus_pos_of_kodairaDimension_one
    (hk : kodairaDimension E X = 1) : ∀ᶠ n : ℕ in atTop, 0 < plurigenus E X n := by
  filter_upwards [h.eventually_plurigenus_of_pos hm ((h.kodairaDimension_eq_one_iff_pos hm).mp hk)]
    with n hn
  exact hn.2.1

end ComplexGeometry.IsEllipticFibration
