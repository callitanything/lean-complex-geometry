module

import ComplexGeometry.Surface.OneForm.FullPeriods
import ComplexGeometry.Surface.AlgebraicDimension.CanonicalZeroCase
import ComplexGeometry.Surface.AlgebraicDimension.PositivePencil
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves

/-!
# A positive-genus image in the residual curve test
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CurveDivisor

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2}
  (ha : algebraicDimension E X = 2)
  (h : (canonicalLine E X).IsNefOnCurves d)
  (hk : kodairaDimension E X = ⊥)

include ha h hk

/-- Separate existence of the fibration from all bounds on its fiber genus.
The numerical alternatives refer to the Betti bound in the presence
of a line of positive self-intersection and to the top cohomology of a line. -/
theorem exists_positive_genus_image_or_obstruction :
    (∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (p : X → C), ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p ∧
      Surjective p ∧ IsOpenMap p ∧ (∀ c, IsConnected (p ⁻¹' {c})) ∧
      0 < finrank ℂ (holomorphicCohomology E X 1) ∧ finrank ℂ (holomorphicCohomology E X 1) ≤ curveGenus C) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber d A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases canonical_zero_case_or_excess ha h hk with ⟨_,_,_,hq⟩ | he
  · by_cases hb : ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤ firstBettiNumber X
    · have hg := (kodairaDimension_eq_bot_iff E X).mp hk 1 Nat.zero_lt_one
      obtain ⟨C,t,c,u,hT,hK,hC,hn,p,hp,hs,ho,hf,hl⟩ :=
        exists_curve_of_full_periods_of_plurigenus_one_eq_zero d hg rfl hq hb
      exact Or.inl ⟨C,t,c,u,hT,hK,hC,hn,p,hp,hs,ho,hf,hq,hl⟩
    obtain ⟨A,_,_,_,_,_,hA,_⟩ := exists_positive_pencil d ha
    exact Or.inr (Or.inl ⟨A,hA,lt_of_not_ge hb⟩)
  exact Or.inr (Or.inr he)

end ComplexGeometry
