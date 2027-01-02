module

import ComplexGeometry.Fibration.Evaluation.Ratio.Divisor
import ComplexGeometry.Fibration.Evaluation.Power.DirectImage
import ComplexGeometry.Fibration.Connected.CodiscreteFibers
import ComplexGeometry.Manifold.Chart.ChartCovers
public import ComplexGeometry.Fibration.DirectImage.TrivialRegularFiber
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatio
public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLine
import ComplexGeometry.Fibration.Curve.CurveSurjection
import ComplexGeometry.Fibration.DirectImage.Criterion
import ComplexGeometry.Fibration.DirectImage.RankOne.GenericTriviality
import ComplexGeometry.Fibration.DirectImage.RankOne.ProperDirectGerm
import ComplexGeometry.Fibration.Evaluation.Ratio.FirstFiberOrder
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# All powers from triviality on general connected fibers

One base line and one rational divisor with coefficients in the
half-open unit interval work simultaneously in all degrees.
A compact base or an open disk has a countable compact exhaustion.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory CurveDivisor

variable {E F ι : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {L : LineCocycle E M ι} (hpr : IsProperMap p)
  [T2Space M] [T2Space B] [PreconnectedSpace M] [Nontrivial B]
  (ht : ∀ᶠ b in Filter.codiscrete B, ∃ hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
      IsConnected (p ⁻¹' {b}) ∧ L.IsTrivialOnRegularFiber e hp b hd)

include hpr ht in
theorem exists_roundedLine_of_trivial_restriction [SigmaCompactSpace B] :
    ∃ (A : LineCocycle ℂ B B) (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj L.moduleSheaf)
      (Q : Function.locallyFinsupp B ℚ),
        (∀ b, HasFiberRatioAt hp (evaluationHom hp φ.hom) b (Q b)) ∧
        (∀ b, 0 ≤ Q b ∧ Q b < 1) ∧
        (∀ b, HasVerticalOrderAt hp (evaluationHom hp φ.hom) b 0) ∧
        ∀ k : ℕ, Nonempty ((roundedLine A Q k).moduleSheaf ≅
          (holomorphicPushforward hp).obj (L.power k).moduleSheaf) ∧
          Module.finrank ℂ (L.power k).sections = Module.finrank ℂ (roundedLine A Q k).sections := by
  let : SecondCountableTopology M := secondCountable_of_properMap E hpr
  have hr := generic_rank_one_of_trivial_restriction e hp hpr ht
  have hs : Surjective p := surjective_of_generic_rank_one hp hpr.isClosedMap hr
  have ho : IsOpenMap p := isOpenMap_of_surjective_to_curve hp hs
  have hcod : ∀ᶠ b in Filter.codiscrete B, IsConnected (p ⁻¹' {b}) := by
    filter_upwards [ht] with b hb
    exact hb.choose_spec.1
  have hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}) := by
    intro b _
    exact (isConnected_fiber_of_codiscrete hpr ho hcod b).isPreconnected
  obtain ⟨A, φ, Q, hQ, huniq⟩ := exists_directImageLine_with_ratios e hp hpr ht
  refine ⟨A, φ, Q, hQ, ?_, ?_, ?_⟩
  · intro b
    exact ⟨(hQ b).nonneg, fiberRatio_lt_one_of_evaluation hp ho hs hpr.isClosedMap φ (hQ b)⟩
  · intro b
    exact ((hQ b).order_zero_iff ho hpr.isClosedMap hs).mpr
      (fiberRatio_lt_one_of_evaluation hp ho hs hpr.isClosedMap φ (hQ b))
  · intro k
    exact ⟨⟨evaluationPowerImageIso hp ho hs hpr hconn φ hQ k⟩,
      finrank_power_of_evaluation hp ho hs hpr hconn φ hQ k⟩

end ComplexGeometry.LineCocycle
