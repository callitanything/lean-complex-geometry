module

import ComplexGeometry.Fibration.Connected.GeneralFibers
import ComplexGeometry.Fibration.Evaluation.Power.EvaluationPowerTest
import ComplexGeometry.Fibration.Evaluation.Power.EvaluationPowerRatio
import ComplexGeometry.Manifold.Chart.ChartCovers
public import ComplexGeometry.Fibration.Canonical.ProportionalFiber
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedLine
import ComplexGeometry.Fibration.Evaluation.Power.DirectImage

/-!
# Evaluation of all powers from connected general fibers

Surjectivity, openness and the hypotheses on regular fibers follow
from properness and connectedness away from a closed discrete set.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory CurveDivisor

variable {E F ι κ : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p)
  [T2Space M] [T2Space B] [CompactSpace B] [ConnectedSpace M] [Nonempty B]
  (hconn : ∀ᶠ b in Filter.codiscrete B, IsConnected (p ⁻¹' {b}))
  {L : LineCocycle E M ι} {A : LineCocycle ℂ B κ}
  (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj L.moduleSheaf)
  {Q : Function.locallyFinsupp B ℚ} (h : ∀ b, HasFiberRatioAt hp (evaluationHom hp φ.hom) b (Q b))

include e hpr hconn φ h

omit [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] e in
open scoped Classical in
theorem orderOf_of_connected_general_fibers :
    orderOf L.picardClass =
      if ∀ b, HasProportionalFiberAt hp (evaluationHom hp φ.hom) b (Q b) then
        commonDenominator Q * orderOf (clearedLine A Q).picardClass
      else 0 := by
  let : SecondCountableTopology E :=
    (ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm :
      E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ)).toHomeomorph.secondCountableTopology
  let : SecondCountableTopology M := secondCountable_of_properMap E hpr
  obtain ⟨ho, hs, hf⟩ := isOpenMap_and_connected_fibers hp hpr hconn
  have hpre : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}) := fun b _ ↦ (hf b).isPreconnected
  exact orderOf_eq_ite_of_evaluation hp ho hs hpr hpre φ h

omit [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] e in
theorem exists_power_evaluation_of_connected_general_fibers :
    ∀ k : ℕ, ∃ ψ : (roundedLine A Q k).moduleSheaf ≅
        (holomorphicPushforward hp).obj (L.power k).moduleSheaf,
      (∀ b, HasFiberRatioAt hp (evaluationHom hp ψ.hom) b (Int.fract ((k : ℚ) * Q b))) ∧
      (0 < k → ((∀ x, (evaluationHom hp ψ.hom).val x ≠ 0) ↔
        commonDenominator Q ∣ k ∧
          ∀ b, HasProportionalFiberAt hp (evaluationHom hp φ.hom) b (Q b))) := by
  let : SecondCountableTopology E :=
    (ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm :
      E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ)).toHomeomorph.secondCountableTopology
  let : SecondCountableTopology M := secondCountable_of_properMap E hpr
  obtain ⟨ho, hs, hf⟩ := isOpenMap_and_connected_fibers hp hpr hconn
  have hpre : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}) := fun b _ ↦ (hf b).isPreconnected
  intro k
  let ψ := evaluationPowerImageIso hp ho hs hpr hpre φ h k
  refine ⟨ψ, ?_, ?_⟩
  · intro b
    exact hasFiberRatioAt_evaluation_power hp ho hs hpr hpre φ h k ψ b
  · intro hk
    exact evaluation_power_nowhere_zero_iff hp ho hs hpr hpre φ h k ψ hk

end ComplexGeometry.LineCocycle
