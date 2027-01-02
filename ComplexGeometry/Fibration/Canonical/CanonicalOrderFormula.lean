module

import ComplexGeometry.Fibration.Evaluation.Power.IntrinsicPowerOrder
import ComplexGeometry.Fibration.Canonical.CanonicalCurveDimension
public import ComplexGeometry.Curve.Degree.Basic
public import ComplexGeometry.Fibration.Canonical.ProportionalFiber
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedLine
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Fibration.Evaluation.Power.EvaluationPowerRatio
import ComplexGeometry.Fibration.Evaluation.Power.EvaluationPowerTest
import ComplexGeometry.Fibration.Evaluation.Rounding.ZeroRoundingLoss

/-!
# Canonical order and evaluation at the common denominator

The hypotheses concern the given map, including the triviality of the
canonical class on the indicated regular fibers. After clearing
denominators the ratio vanishes everywhere. Proportionality determines
whether the evaluation map is nowhere zero.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology ENat Classical

namespace ComplexGeometry.LineCocycle

open CategoryTheory CurveDivisor

variable {E F : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p)
  [T2Space M] [T2Space B] [CompactSpace B] [ConnectedSpace M] [ConnectedSpace B]
  {S : Set B} (hS : S.Finite)
  (hd : ∀ b ∉ S, ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hconn : ∀ b ∉ S, IsConnected (p ⁻¹' {b}))

include hpr hS hconn

theorem exists_canonical_order_formula
    (ht : ∀ b, ∀ hb : b ∉ S, (regularFiberAtlas e hp b (hd b hb)).order = 1) :
    ∃ (A : LineCocycle ℂ B B) (φ : A.moduleSheaf ≅
        (holomorphicPushforward hp).obj (canonicalLine E M).moduleSheaf)
      (Q : Function.locallyFinsupp B ℚ),
        (∀ b, HasFiberRatioAt hp (evaluationHom hp φ.hom) b (Q b)) ∧
        (∀ b, 0 ≤ Q b ∧ Q b < 1) ∧ (∀ b ∉ S, Q b = 0) ∧
        (∀ k : ℕ, plurigenus E M k = Module.finrank ℂ (roundedLine A Q k).sections) ∧
        (kodairaDimension E M =
          if rationalDegree Q A.degree < 0 then ⊥
          else if 0 < rationalDegree Q A.degree then 1
          else if (clearedLine A Q).IsTorsion then 0 else ⊥) ∧
        (canonicalOrder E M =
          if ∀ b, HasProportionalFiberAt hp (evaluationHom hp φ.hom) b (Q b) then
            commonDenominator Q * orderOf (clearedLine A Q).picardClass
          else 0) ∧
        ∃ ψ : (clearedLine A Q).moduleSheaf ≅ (holomorphicPushforward hp).obj
            ((canonicalLine E M).power (commonDenominator Q)).moduleSheaf,
          (∀ b, HasFiberRatioAt hp (evaluationHom hp ψ.hom) b 0) ∧
          ((∀ x, (evaluationHom hp ψ.hom).val x ≠ 0) ↔
            ∀ b, HasProportionalFiberAt hp (evaluationHom hp φ.hom) b (Q b)) := by
  obtain ⟨A, φ, Q, hQ, hbound, hzero, hdim, hperiod, hkod⟩ :=
    exists_canonical_kodaira_formula e hp hpr hS hd hconn ht
  have hgeneral : ∀ᶠ b in Filter.codiscrete B, IsConnected (p ⁻¹' {b}) := by
    have hn : Sᶜ ∈ Filter.codiscrete B := compl_mem_codiscrete_iff.mpr ⟨hS.isClosed, hS.isDiscrete⟩
    filter_upwards [hn] with b hb
    exact hconn b hb
  have hord := orderOf_of_connected_general_fibers hp hpr hgeneral φ hQ
  obtain ⟨ψ, hψ, hψne⟩ :=
    exists_power_evaluation_of_connected_general_fibers hp hpr hgeneral φ hQ (commonDenominator Q)
  refine ⟨A, φ, Q, hQ, hbound, hzero, hdim, hkod, ?_, ψ, ?_, ?_⟩
  · simpa only [orderOf_canonicalLine] using hord
  · intro b
    have hz : Int.fract ((commonDenominator Q : ℚ) * Q b) = 0 := by
      unfold Int.fract
      rw [← roundedDivisor_apply, roundedDivisor_commonDenominator, sub_self]
    simpa only [clearedLine, hz] using hψ b
  · simpa only [clearedLine, dvd_refl, true_and] using hψne (commonDenominator_pos Q)

end ComplexGeometry.LineCocycle
