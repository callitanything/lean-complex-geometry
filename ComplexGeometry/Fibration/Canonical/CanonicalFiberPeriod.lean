module

import ComplexGeometry.Fibration.Canonical.CanonicalCurveDimension
import ComplexGeometry.Fibration.Canonical.FiberOrderDivides
import ComplexGeometry.Manifold.Canonical.Ring.FullPeriod
public import ComplexGeometry.Curve.Degree.Basic
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedLine
public import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatio
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.PlurigenusPeriod

/-!
# All plurigenera when the general fiber has fixed finite canonical order

The common degree is now the exact order on each indicated fiber.
This makes it possible to determine the missing degrees and the first
nonzero degree in the case of rational degree zero.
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

theorem exists_plurigenus_of_fiberOrder {d : ℕ} (hdpos : 0 < d)
    (ht : ∀ b, ∀ hb : b ∉ S, (regularFiberAtlas e hp b (hd b hb)).order = d) :
    ∃ (A : LineCocycle ℂ B B) (φ : A.moduleSheaf ≅
        (holomorphicPushforward hp).obj ((canonicalLine E M).power d).moduleSheaf)
      (Q : Function.locallyFinsupp B ℚ),
        (∀ b, HasFiberRatioAt hp (evaluationHom hp φ.hom) b (Q b)) ∧
        (∀ b, 0 ≤ Q b ∧ Q b < 1) ∧ (∀ b ∉ S, Q b = 0) ∧
        (∀ m : ℕ, plurigenus E M m =
          if d ∣ m then Module.finrank ℂ (roundedLine A Q (m / d)).sections else 0) ∧
        (rationalDegree Q A.degree = 0 →
          firstPluricanonicalDegree E M =
            d * (commonDenominator Q * orderOf (clearedLine A Q).picardClass) ∧
          ∀ m : ℕ, plurigenus E M m =
            if d * (commonDenominator Q * orderOf (clearedLine A Q).picardClass) ∣ m
              then 1 else 0) ∧
        kodairaDimension E M =
          if rationalDegree Q A.degree < 0 then ⊥
          else if 0 < rationalDegree Q A.degree then 1
          else if (clearedLine A Q).IsTorsion then 0 else ⊥ := by
  let : CompactSpace M := ⟨by simpa using hpr.isCompact_preimage isCompact_univ⟩
  obtain ⟨A, φ, Q, hQ, hbound, hzero, hdim, hperiod, hkod⟩ :=
    exists_canonicalPower_kodaira_formula e hp hpr hS hd hconn hdpos
      (fun b hb ↦ (ht b hb).symm ▸ dvd_refl d)
  have hv : ∀ m : ℕ, ¬ d ∣ m → plurigenus E M m = 0 := by
    intro m hm
    exact plurigenus_eq_zero_of_fiberOrder e hp hpr hS hd hconn hdpos ht hm
  refine ⟨A, φ, Q, hQ, hbound, hzero, ?_, ?_, hkod⟩
  · intro m
    by_cases hm : d ∣ m
    · obtain ⟨k, rfl⟩ := hm
      rw [ite_eq_left (dvd_mul_right d k), Nat.mul_div_cancel_left k hdpos]
      exact hdim k
    · simp [hm, hv m hm]
  · intro hz
    have hall := plurigenus_of_period_and_vanishing (E := E) (M := M) hdpos (hperiod hz) hv
    exact ⟨firstPluricanonicalDegree_eq_of_period hall, hall⟩

end ComplexGeometry.LineCocycle
