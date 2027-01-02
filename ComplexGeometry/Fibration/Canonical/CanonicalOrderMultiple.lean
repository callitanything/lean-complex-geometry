module

import ComplexGeometry.Fibration.Evaluation.Power.IntrinsicPowerOrder
import ComplexGeometry.Fibration.Canonical.RegularOrderDivides
import ComplexGeometry.Fibration.Canonical.CanonicalFiberPeriod
public import ComplexGeometry.Curve.Degree.Basic
public import ComplexGeometry.Fibration.Canonical.ProportionalFiber
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedLine
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.PlurigenusPeriod
import ComplexGeometry.Fibration.Connected.CodiscreteFibers
import ComplexGeometry.Fibration.Canonical.CanonicalFiberFormula
import ComplexGeometry.Fibration.Evaluation.Power.EvaluationPowerTest
import ComplexGeometry.Fibration.Evaluation.Rounding.ZeroRoundingLoss

/-!
# Canonical order for general fibers of constant finite canonical order

At rational degree zero, the formula compares the first degree with
a nonzero pluricanonical section and the order of the canonical line
using the proportionality of the evaluation data.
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

theorem exists_canonicalOrder_of_fiberOrder {d : ℕ} (hdpos : 0 < d)
    (ht : ∀ b, ∀ hb : b ∉ S, (regularFiberAtlas e hp b (hd b hb)).order = d) :
    ∃ (A : LineCocycle ℂ B B) (φ : A.moduleSheaf ≅
        (holomorphicPushforward hp).obj ((canonicalLine E M).power d).moduleSheaf)
      (Q : Function.locallyFinsupp B ℚ),
        (∀ b, HasFiberRatioAt hp (evaluationHom hp φ.hom) b (Q b)) ∧
        (∀ b, 0 ≤ Q b ∧ Q b < 1) ∧ (∀ b ∉ S, Q b = 0) ∧
        (∀ m : ℕ, plurigenus E M m =
          if d ∣ m then Module.finrank ℂ (roundedLine A Q (m / d)).sections else 0) ∧
        (rationalDegree Q A.degree = 0 →
          firstPluricanonicalDegree E M = d * (commonDenominator Q * orderOf (clearedLine A Q).picardClass)) ∧
        (kodairaDimension E M =
          if rationalDegree Q A.degree < 0 then ⊥
          else if 0 < rationalDegree Q A.degree then 1
          else if (clearedLine A Q).IsTorsion then 0 else ⊥) ∧
        canonicalOrder E M =
          if ∀ b, HasProportionalFiberAt hp (evaluationHom hp φ.hom) b (Q b) then
            d * (commonDenominator Q * orderOf (clearedLine A Q).picardClass)
          else 0 := by
  have hcod : Sᶜ ∈ Filter.codiscrete B := compl_mem_codiscrete_iff.mpr ⟨hS.isClosed, hS.isDiscrete⟩
  have hgeneric : ∀ᶠ b in Filter.codiscrete B, IsConnected (p ⁻¹' {b}) := by
    filter_upwards [hcod] with b hb
    exact hconn b hb
  obtain ⟨A, φ, Q, hQ, hbound, hzero, hdim, hperiod, hkod⟩ :=
    exists_plurigenus_of_fiberOrder e hp hpr hS hd hconn hdpos ht
  have hnonempty : (Sᶜ).Nonempty := (dense_of_mem_codiscrete_curve hcod).nonempty
  obtain ⟨b, hb⟩ := hnonempty
  have hdiv : d ∣ canonicalOrder E M := by
    have hh := regularFiberOrder_dvd_canonicalOrder e hp b (hd b hb)
    simpa only [ht b hb] using hh
  have hpow := orderOf_of_connected_general_fibers hp hpr hgeneric φ hQ
  refine ⟨A, φ, Q, hQ, hbound, hzero, hdim, ?_, hkod, ?_⟩
  · intro hz
    exact (hperiod hz).1
  · rw [canonicalOrder_eq_mul_orderOf_power hdiv, hpow]
    split_ifs <;> simp

end ComplexGeometry.LineCocycle
