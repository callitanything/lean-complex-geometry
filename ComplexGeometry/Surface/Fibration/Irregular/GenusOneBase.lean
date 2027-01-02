module

import ComplexGeometry.Surface.Fibration.Irregular.PositiveGenus
import ComplexGeometry.Surface.Fibration.Irregular.ImageNumbers
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Elliptic.Fibers
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Surface.Fibration.Divisor.NefCanonicalGenus

/-!
# The genus-one base and the remaining higher-genus fibration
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

/-- The remaining geometric case has base genus one, arithmetic genus at
least two on every full fiber and genus at least two on every regular
fiber. No regularity assumption on the morphism is needed. -/
theorem exists_genus_one_base_or_obstruction :
    (∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (p : X → C)
      (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p),
      Surjective p ∧ IsOpenMap p ∧ (∀ c, IsConnected (p ⁻¹' {c})) ∧
      curveGenus C = 1 ∧ finrank ℂ (holomorphicCohomology E X 1) = 1 ∧
      firstBettiNumber X = 2 ∧ canonicalSquare X d = 0 ∧
      finrank ℂ (holomorphicCohomology E X 2) = 0 ∧ structureEulerChar E X = 0 ∧
      (∀ b, 2 ≤ arithmeticGenus (fiberDivisorSection hp b)) ∧
      ∀ (e : E ≃ₗ[ℂ] ℂ × ℂ) (b : C) (hr : ∀ x, p x = b →
        Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)), 2 ≤ (regularFiberAtlas e hp b hr).genus) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber d A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases exists_positive_genus_image_or_obstruction ha h hk with
    ⟨C,t,c,u,hT,hK,hC,hn,p,hp,hs,ho,hf,hpos,hl⟩ | he
  · rcases curve_image_numbers_or_excess ha h hk hp hs hf hpos hl with
      ⟨hg,hq,hb,hz,ht,hχ⟩ | he
    · exact Or.inl ⟨C,t,c,u,hT,hK,hC,hn,p,hp,hs,ho,hf,hg,hq,hb,hz,ht,hχ,
        two_le_arithmeticGenus_fiber_of_nef_of_bot ha h hk hp hs,
        fun e b hr ↦ two_le_genus_regularFiber_of_nef_of_bot ha h hk hp hs b e hr (hf b)⟩
    exact Or.inr (Or.inr he)
  exact Or.inr he

end ComplexGeometry
