module

import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedKodaira
import ComplexGeometry.Fibration.Canonical.CanonicalFiberFormula
import ComplexGeometry.Fibration.Connected.CodiscreteFibers
public import ComplexGeometry.Curve.Degree.Basic
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedLine
public import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatio
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLinePeriod

/-!
# The numerical Kodaira dimension formula from the geometry of general fibers

The proper map determines the base line and the rational divisor.
A common positive multiple of the fiber orders suffices for Kodaira
dimension. The period then describes the corresponding progression.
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

theorem exists_canonicalPower_kodaira_formula {d : ℕ} (hdpos : 0 < d)
    (ht : ∀ b, ∀ hb : b ∉ S, (regularFiberAtlas e hp b (hd b hb)).order ∣ d) :
    ∃ (A : LineCocycle ℂ B B) (φ : A.moduleSheaf ≅
        (holomorphicPushforward hp).obj ((canonicalLine E M).power d).moduleSheaf)
      (Q : Function.locallyFinsupp B ℚ),
        (∀ b, HasFiberRatioAt hp (evaluationHom hp φ.hom) b (Q b)) ∧
        (∀ b, 0 ≤ Q b ∧ Q b < 1) ∧ (∀ b ∉ S, Q b = 0) ∧
        (∀ k : ℕ, plurigenus E M (d * k) = Module.finrank ℂ (roundedLine A Q k).sections) ∧
        (rationalDegree Q A.degree = 0 → ∀ k : ℕ, plurigenus E M (d * k) =
          if commonDenominator Q * orderOf (clearedLine A Q).picardClass ∣ k then 1 else 0) ∧
        kodairaDimension E M =
          if rationalDegree Q A.degree < 0 then ⊥
          else if 0 < rationalDegree Q A.degree then 1
          else if (clearedLine A Q).IsTorsion then 0 else ⊥ := by
  let : CompactSpace M := ⟨by simpa using hpr.isCompact_preimage isCompact_univ⟩
  let b : B := Classical.choice inferInstance
  let : (𝓝[≠] b).NeBot := nhdsNE_neBot_curve b
  have he : ∀ᶠ c in 𝓝[≠] b, c ≠ b := self_mem_nhdsWithin
  obtain ⟨c, hc⟩ := he.exists
  let : Nontrivial B := ⟨⟨c, b, hc⟩⟩
  obtain ⟨A, φ, Q, hQ, hbound, horder, hne, hzero, himage⟩ :=
    exists_canonicalPower_directImage_formula e hp hpr hS hd hconn d ht
  have hdim : ∀ k : ℕ, plurigenus E M (d * k) =
      Module.finrank ℂ (roundedLine A Q k).sections := fun k ↦ (himage k).2
  refine ⟨A, φ, Q, hQ, hbound, hzero, hdim, ?_, ?_⟩
  · intro hz k
    rw [hdim k]
    exact finrank_roundedLine_of_zero A Q k hz
  · exact kodairaDimension_of_roundedLine hdpos A Q hdim

theorem exists_canonical_kodaira_formula
    (ht : ∀ b, ∀ hb : b ∉ S, (regularFiberAtlas e hp b (hd b hb)).order = 1) :
    ∃ (A : LineCocycle ℂ B B) (φ : A.moduleSheaf ≅
        (holomorphicPushforward hp).obj (canonicalLine E M).moduleSheaf)
      (Q : Function.locallyFinsupp B ℚ),
        (∀ b, HasFiberRatioAt hp (evaluationHom hp φ.hom) b (Q b)) ∧
        (∀ b, 0 ≤ Q b ∧ Q b < 1) ∧ (∀ b ∉ S, Q b = 0) ∧
        (∀ k : ℕ, plurigenus E M k = Module.finrank ℂ (roundedLine A Q k).sections) ∧
        (rationalDegree Q A.degree = 0 → ∀ k : ℕ, plurigenus E M k =
          if commonDenominator Q * orderOf (clearedLine A Q).picardClass ∣ k then 1 else 0) ∧
        kodairaDimension E M =
          if rationalDegree Q A.degree < 0 then ⊥
          else if 0 < rationalDegree Q A.degree then 1
          else if (clearedLine A Q).IsTorsion then 0 else ⊥ := by
  let : CompactSpace M := ⟨by simpa using hpr.isCompact_preimage isCompact_univ⟩
  let b : B := Classical.choice inferInstance
  let : (𝓝[≠] b).NeBot := nhdsNE_neBot_curve b
  have he : ∀ᶠ c in 𝓝[≠] b, c ≠ b := self_mem_nhdsWithin
  obtain ⟨c, hc⟩ := he.exists
  let : Nontrivial B := ⟨⟨c, b, hc⟩⟩
  obtain ⟨A, φ, Q, hQ, hbound, horder, hne, hzero, himage⟩ :=
    exists_canonical_directImage_formula e hp hpr hS hd hconn ht
  have hdim : ∀ k : ℕ, plurigenus E M k =
      Module.finrank ℂ (roundedLine A Q k).sections := fun k ↦ (himage k).2
  have hprog : ∀ k : ℕ, plurigenus E M (1 * k) =
      Module.finrank ℂ (roundedLine A Q k).sections := by simpa using hdim
  refine ⟨A, φ, Q, hQ, hbound, hzero, hdim, ?_, ?_⟩
  · intro hz k
    rw [hdim k]
    exact finrank_roundedLine_of_zero A Q k hz
  · exact kodairaDimension_of_roundedLine (by decide : 0 < 1) A Q hprog

end ComplexGeometry.LineCocycle
