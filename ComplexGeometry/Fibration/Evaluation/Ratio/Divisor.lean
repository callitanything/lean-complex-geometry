module

import ComplexGeometry.Fibration.DirectImage.RankOne.GenericTriviality
import ComplexGeometry.Curve.Divisor.Section.RatioFunction
public import ComplexGeometry.Fibration.DirectImage.TrivialRegularFiber
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatio
public import Mathlib.Topology.LocallyFinsupp
import ComplexGeometry.Fibration.Curve.CurveSurjection
import ComplexGeometry.Fibration.DirectImage.RankOne.IsolatedDirectFrame
import ComplexGeometry.Fibration.DirectImage.RankOne.ProperDirectGerm

/-!
# The evaluation divisor of a line trivial on general fibers

The line on the base comes from the direct image, and its
evaluation determines the rational divisor uniquely.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory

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

include hpr ht

omit [T2Space M] in
theorem existsUnique_ratioDivisor_of_evaluation {κ : Type*} {A : LineCocycle ℂ B κ}
    (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj L.moduleSheaf) :
    ∃! Q : Function.locallyFinsupp B ℚ, ∀ b, HasFiberRatioAt hp (evaluationHom hp φ.hom) b (Q b) := by
  have hr := generic_rank_one_of_trivial_restriction e hp hpr ht
  have hsur : Surjective p := surjective_of_generic_rank_one hp hpr.isClosedMap hr
  have ho : IsOpenMap p := isOpenMap_of_surjective_to_curve hp hsur
  exact (existsUnique_ratioDivisor_iff hp ho hpr hsur).mpr
    (eventually_evaluationHom_ne_zero e hp hpr φ ht)

theorem exists_directImageLine_with_ratios :
    ∃ (A : LineCocycle ℂ B B) (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj L.moduleSheaf),
      ∃! Q : Function.locallyFinsupp B ℚ, ∀ b, HasFiberRatioAt hp (evaluationHom hp φ.hom) b (Q b) := by
  have hr := generic_rank_one_of_trivial_restriction e hp hpr ht
  obtain ⟨A, ⟨φ⟩⟩ := exists_directImageLine_of_generic_rank_one hp hpr hr
  exact ⟨A, φ, existsUnique_ratioDivisor_of_evaluation e hp hpr ht φ⟩

end ComplexGeometry.LineCocycle
