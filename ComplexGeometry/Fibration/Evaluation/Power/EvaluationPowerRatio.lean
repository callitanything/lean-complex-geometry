module

import ComplexGeometry.Fibration.Evaluation.Power.EvaluationPowerValue
import ComplexGeometry.Fibration.Evaluation.Floor.RemainderComparison
import ComplexGeometry.Fibration.Evaluation.Floor.RemainderRatio
import ComplexGeometry.Fibration.Evaluation.Ratio.TransportRatio
public import ComplexGeometry.Fibration.Canonical.ProportionalFiber
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.Evaluation.Floor.FloorRemainder
public import ComplexGeometry.Fibration.Evaluation.Ratio.RationalDegree
import ComplexGeometry.Fibration.DirectImage.Adjunction
import ComplexGeometry.Fibration.VerticalDivisor.UniqueDirectImage

/-!
# Intrinsic ratios and base loci of evaluation for all powers

For every presentation of the direct image of a power, the local ratio
is the fractional part of the scaled ratio for the original line.
Vanishing of this fraction need not make evaluation surjective.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory CurveDivisor

variable {E ι : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {L : LineCocycle E M ι} [T1Space B]
  (ho : IsOpenMap p) (hs : Surjective p) (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
  {κ : Type*} {A : LineCocycle ℂ B κ}
  (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj L.moduleSheaf)
  {Q : Function.locallyFinsupp B ℚ} (h : ∀ b, HasFiberRatioAt hp (evaluationHom hp φ.hom) b (Q b))
  {μ : Type*} (k : ℕ) {C : LineCocycle ℂ B μ}
  (ψ : C.moduleSheaf ≅ (holomorphicPushforward hp).obj (L.power k).moduleSheaf)

include hconn in
private theorem exists_evaluation_remainder_iso :
    ∃ θ : (floorRemainderLine ho hpr.isClosedMap hs h k).Iso
        ((C.pullback hp).homLine (L.power k)),
      θ.sectionsEquiv (floorRemainder ho hpr.isClosedMap hs h k) =
        evaluationHom hp ψ.hom := by
  obtain ⟨θ, hθ⟩ := exists_iso_floorRemainderLine hp ho hpr.isClosedMap hs φ h k
  let η := evaluationPowerImageIso hp ho hs hpr hconn φ h k
  have hsec : θ.sectionsEquiv (floorRemainder ho hpr.isClosedMap hs h k) =
      evaluationHom hp η.hom := by
    apply Subtype.ext
    funext x
    rw [Iso.sectionsEquiv_apply, hθ x, one_mul]
    exact (evaluationHom_power_apply hp ho hs hpr hconn φ h k x).symm
  have hη : IsIso (directMap hp (evaluationHom hp η.hom)) := by
    rw [directMap_evaluationHom]
    infer_instance
  have hψ : IsIso (directMap hp (evaluationHom hp ψ.hom)) := by
    rw [directMap_evaluationHom]
    infer_instance
  obtain ⟨δ, hδ⟩ := exists_directImage_remainder_iso hp hη hψ
  refine ⟨θ.trans δ, ?_⟩
  have he : (θ.trans δ).sectionsEquiv (floorRemainder ho hpr.isClosedMap hs h k) =
      δ.sectionsEquiv (θ.sectionsEquiv (floorRemainder ho hpr.isClosedMap hs h k)) := by
    apply Subtype.ext
    funext x
    simp only [Iso.sectionsEquiv_apply, Iso.trans_hom_apply, mul_assoc]
  rw [he, hsec, hδ]

include ho hs hpr hconn φ h

theorem hasFiberRatioAt_evaluation_power (b : B) :
    HasFiberRatioAt hp (evaluationHom hp ψ.hom) b (Int.fract ((k : ℚ) * Q b)) := by
  obtain ⟨θ, hθ⟩ := exists_evaluation_remainder_iso hp ho hs hpr hconn φ h k ψ
  have hr := (hasFiberRatioAt_floorRemainder ho hpr.isClosedMap hs h k b).map_iso θ
  rw [hθ] at hr
  have hn : (0 : ℚ) ≤ (k : ℚ) * Q b := mul_nonneg (Nat.cast_nonneg _) (h b).nonneg
  have he : ((floorDivisor ho hpr.isClosedMap hs h k b).toNat : ℚ) =
      (⌊(k : ℚ) * Q b⌋ : ℤ) := by
    rw [floorDivisor_apply, Int.toNat_natCast]
    exact_mod_cast Int.natCast_floor_eq_floor hn
  simpa only [Int.fract, he] using hr

theorem evaluation_power_nowhere_zero_iff [CompactSpace B] (hk : 0 < k) :
    (∀ x, (evaluationHom hp ψ.hom).val x ≠ 0) ↔
      commonDenominator Q ∣ k ∧
        ∀ b, HasProportionalFiberAt hp (evaluationHom hp φ.hom) b (Q b) := by
  obtain ⟨θ, hθ⟩ := exists_evaluation_remainder_iso hp ho hs hpr hconn φ h k ψ
  have he : (∀ x, (evaluationHom hp ψ.hom).val x ≠ 0) ↔
      ∀ x, (floorRemainder ho hpr.isClosedMap hs h k).val x ≠ 0 := by
    rw [← hθ]
    constructor
    · intro hh x hx
      apply hh x
      rw [Iso.sectionsEquiv_apply, hx, mul_zero]
    · intro hh x
      rw [Iso.sectionsEquiv_apply]
      exact mul_ne_zero (θ.ne_zero x) (hh x)
  rw [he, floorRemainder_nowhere_zero_iff_dvd ho hpr.isClosedMap hs h k hk]
  have hQ : ratioDivisor ho hpr.isClosedMap hs h = Q := by
    ext b
    exact ratioDivisor_apply ho hpr.isClosedMap hs h b
  rw [hQ]

end ComplexGeometry.LineCocycle
