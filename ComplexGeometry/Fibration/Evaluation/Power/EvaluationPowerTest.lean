module

import ComplexGeometry.Fibration.Evaluation.EvaluationFactors
import ComplexGeometry.Fibration.Evaluation.Floor.RemainderTorsion
public import ComplexGeometry.Fibration.Canonical.ProportionalFiber
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedLine
import ComplexGeometry.LineBundle.Picard.Order

/-!
# Exactly which positive powers are trivial

For any direct image line with evaluation ratios, the two conditions
are divisibility by the base period and proportionality on every fiber.
Infinite order is represented by zero.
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
  [CompactSpace B] [ConnectedSpace M]

include ho hs hpr hconn φ h

theorem isTrivial_power_iff_of_evaluation {k : ℕ} (hk : 0 < k) :
    (L.power k).IsTrivial ↔
      commonDenominator Q * orderOf (clearedLine A Q).picardClass ∣ k ∧
        ∀ b, HasProportionalFiberAt hp (evaluationHom hp φ.hom) b (Q b) := by
  let : CompactSpace M := ⟨by simpa using hpr.isCompact_preimage isCompact_univ⟩
  have hQ : ratioDivisor ho hpr.isClosedMap hs h = Q := by
    ext b
    rfl
  have hrem := floorRemainderLine_isTrivial_iff_dvd ho hpr.isClosedMap hs h k hk
  rw [hQ] at hrem
  have hperiod : (roundedLine A Q k).IsTrivial ∧ commonDenominator Q ∣ k ↔
      commonDenominator Q * orderOf (clearedLine A Q).picardClass ∣ k := by
    constructor
    · rintro ⟨ht, hn⟩
      obtain ⟨n, rfl⟩ := hn
      have hd := (isTrivial_roundedLine_mul_iff A Q n).mp ht
      exact Nat.mul_dvd_mul_left _ hd
    · intro hd
      have hn : commonDenominator Q ∣ k := (dvd_mul_right _ _).trans hd
      obtain ⟨n, rfl⟩ := hn
      refine ⟨(isTrivial_roundedLine_mul_iff A Q n).mpr ?_, dvd_mul_right _ _⟩
      exact (Nat.mul_dvd_mul_iff_left (commonDenominator_pos Q)).mp hd
  rw [isTrivial_power_iff_factors hp ho hs hpr hconn φ h k, hrem]
  constructor
  · rintro ⟨ha, hn, hp⟩
    exact ⟨hperiod.mp ⟨ha, hn⟩, hp⟩
  · rintro ⟨hd, hp⟩
    obtain ⟨ha, hn⟩ := hperiod.mpr hd
    exact ⟨ha, hn, hp⟩

open scoped Classical in
theorem orderOf_eq_ite_of_evaluation :
    orderOf L.picardClass =
      if ∀ b, HasProportionalFiberAt hp (evaluationHom hp φ.hom) b (Q b) then
        commonDenominator Q * orderOf (clearedLine A Q).picardClass
      else 0 := by
  classical
  by_cases hprop : ∀ b, HasProportionalFiberAt hp (evaluationHom hp φ.hom) b (Q b)
  · rw [ite_eq_left hprop]
    have hper (k : ℕ) : orderOf L.picardClass ∣ k ↔
        commonDenominator Q * orderOf (clearedLine A Q).picardClass ∣ k := by
      by_cases hk : k = 0
      · subst k
        simp
      · have hp := isTrivial_power_iff_of_evaluation hp ho hs hpr hconn φ h (Nat.pos_of_ne_zero hk)
        rw [L.isTrivial_natPower_iff] at hp
        simpa [hprop] using hp
    exact Nat.dvd_antisymm ((hper _).mpr dvd_rfl) ((hper _).mp dvd_rfl)
  · rw [ite_eq_right hprop]
    apply Nat.eq_zero_of_not_pos
    intro hpos
    have ht : (L.power (orderOf L.picardClass)).IsTrivial :=
      (L.isTrivial_natPower_iff _).mpr dvd_rfl
    exact hprop ((isTrivial_power_iff_of_evaluation hp ho hs hpr hconn φ h hpos).mp ht).2

theorem isTorsion_iff_of_evaluation :
    L.IsTorsion ↔ (clearedLine A Q).IsTorsion ∧
      ∀ b, HasProportionalFiberAt hp (evaluationHom hp φ.hom) b (Q b) := by
  rw [isTorsion_iff_isOfFinOrder, (clearedLine A Q).isTorsion_iff_isOfFinOrder,
    ← orderOf_pos_iff, ← orderOf_pos_iff, orderOf_eq_ite_of_evaluation hp ho hs hpr hconn φ h]
  by_cases hp : ∀ b, HasProportionalFiberAt hp (evaluationHom hp φ.hom) b (Q b)
  · simp [hp, commonDenominator_pos Q]
  · simp [hp]

end ComplexGeometry.LineCocycle
