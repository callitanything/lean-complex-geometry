module

import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberDenominator
import ComplexGeometry.Surface.Elliptic.Canonical.BundleFormula
import ComplexGeometry.Fibration.Evaluation.Power.IntrinsicPowerOrder
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatio
public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLine
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Surface.Elliptic.Fibers
public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberCorrection
import ComplexGeometry.Fibration.Connected.SingleRegularFiber

/-!
# Evaluating pluricanonical systems of a relatively minimal genus one fibration
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CategoryTheory CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFiberAtlas e hp c hd).genus = 1)
  (hm : IsRelativelyMinimal E p)

  (hs : Surjective p)
  {κ : Type*} {R : LineCocycle ℂ B κ} (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)

local notation "A" => R.homLine (canonicalLine ℂ B)
local notation "Q" => multipleFiberCorrection hp hs

include hc hg hm ρ

/-- Evaluation of the pluricanonical image in every degree. In positive
degree it generates at every point exactly when that degree is divisible
by all geometric fiber multiplicities. -/
theorem LineCocycle.exists_elliptic_power_evaluation (k : ℕ) :
    ∃ ψ : (roundedLine A Q k).moduleSheaf ≅
        (holomorphicPushforward hp).obj ((canonicalLine E X).power k).moduleSheaf,
      (∀ b, HasFiberRatioAt hp (evaluationHom hp ψ.hom) b (Int.fract ((k : ℚ) * Q b))) ∧
      (0 < k → ((∀ x, (evaluationHom hp ψ.hom).val x ≠ 0) ↔
        ∀ b, fiberMultiplicity hp hs b ∣ k)) := by
  let : ConnectedSpace X := { toNonempty := hc.nonempty.to_type }
  obtain ⟨φ,_,_,hQ,_⟩ := elliptic_formula_of_firstImage hp e c hd hc hg hm ρ hs
  have hpr := hp.continuous.isProperMap
  have hconn (b : B) := (isPathConnected_fiber_of_one_regularFiber hp hpr hd hc b).isConnected
  have hf' : ∀ b, HasFiberRatioAt hp (evaluationHom hp φ.hom) b (Q b) :=
    fun b ↦ (hQ b).hasFiberRatioAt
  obtain ⟨ψ,hf,hg'⟩ := exists_power_evaluation_of_connected_general_fibers hp hpr
    (Filter.Eventually.of_forall hconn) φ hf' k
  refine ⟨ψ,hf,fun hk ↦ ?_⟩
  rw [hg' hk,commonDenominator_multipleFiberCorrection_dvd_iff]
  exact and_iff_left hQ

end ComplexGeometry
