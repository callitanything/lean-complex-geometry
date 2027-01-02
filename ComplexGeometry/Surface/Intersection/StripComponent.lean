module

public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Removing a component of positive intersection with a nef test line
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2} {ι κ τ : Type}
  {R : LineCocycle E X ι} {s : R.sections} {S : Set X}
  {F : LineCocycle E X κ} {L : LineCocycle E X τ} {t : L.sections}

omit [CompactSpace X] [T2Space X] [ConnectedSpace X] in
theorem IsReducedSection.exists_residual_of_vanishing (hr : R.IsReducedSection s S)
    (ht : t ≠ 0) (hz : ∀ x ∈ S, t.val x = 0) : ∃ v : (R.homLine L).sections, v ≠ 0 := by
  obtain ⟨v, hv⟩ := hr.dividesSection_iff.mpr hz
  refine ⟨v, fun h ↦ ht ?_⟩
  rw [← hv]
  apply Subtype.ext
  funext x
  change v.val x * s.val x = 0
  rw [show v.val x = 0 from congrFun (congrArg Subtype.val h) x, zero_mul]

/-- Remove copies until the remaining section is nonzero somewhere on the curve.
The intersection bound controls this procedure even when the curve is singular. -/
theorem IsReducedSection.exists_strip_component (hr : R.IsReducedSection s S)
    (hf : F.IsNefOnCurves d) (hfr : 0 < F.intersectionNumber d R) (ht : t ≠ 0) :
    ∃ k : ℕ, (k : ℤ) ≤ F.intersectionNumber d L ∧
      ((∀ x ∈ S, t.val x = 0) → 0 < k) ∧
      ∃ (j : Type) (A : LineCocycle E X j) (v : A.sections), (∃ x ∈ S, v.val x ≠ 0) ∧
        L.picardClass = R.picardClass ^ k * A.picardClass := by
  suffices ∀ n : ℕ, F.intersectionNumber d L ≤ n →
      ∃ k : ℕ, (k : ℤ) ≤ F.intersectionNumber d L ∧
      ((∀ x ∈ S, t.val x = 0) → 0 < k) ∧
      ∃ (j : Type) (A : LineCocycle E X j) (v : A.sections), (∃ x ∈ S, v.val x ≠ 0) ∧
        L.picardClass = R.picardClass ^ k * A.picardClass from
    this (F.intersectionNumber d L).toNat (by omega)
  intro n
  induction n using Nat.strong_induction_on generalizing τ L t with
  | ind n ih =>
    intro hn
    have hfl := hf.intersection_nonneg (L.dense_nonzero ht)
    by_cases hz : ∀ x ∈ S, t.val x = 0
    · obtain ⟨v, hv⟩ := hr.exists_residual_of_vanishing ht hz
      have hnn := hf.intersection_nonneg ((R.homLine L).dense_nonzero hv)
      have hfa := F.intersectionNumber_homLine_right d R L
      obtain ⟨k, hk, -, j, A, w, hw, he⟩ :=
        ih (F.intersectionNumber d (R.homLine L)).toNat (by omega) hv (by omega)
      refine ⟨k + 1, by omega, fun _ ↦ Nat.succ_pos k, j, A, w, hw, ?_⟩
      simp only [homLine, picardClass_tensor, picardClass_power, zpow_neg, zpow_one] at he
      rw [pow_succ, mul_comm (R.picardClass ^ k), mul_assoc, ← he, mul_inv_cancel_left]
    · push Not at hz
      exact ⟨0, by omega, fun a ↦ (hz.elim fun x hx ↦ (hx.2 (a x hx.1)).elim),
        τ, L, t, hz, by simp⟩

end ComplexGeometry.LineCocycle
