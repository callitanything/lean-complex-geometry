module

import ComplexGeometry.Surface.Intersection.RestrictResidual
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.Normalization.CompactNormalization
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Adjunction.ArithmeticAdjunction
import ComplexGeometry.Surface.Intersection.StripComponent
import ComplexGeometry.Surface.Normalization.Genus

/-!
# Horizontal components of zero canonical degree and zero total intersection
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

theorem IsReducedSection.intersection_zero_of_component (hr : R.IsReducedSection s S)
    (hf : F.IsNefOnCurves d) (ht : t ≠ 0) (hz : ∀ x ∈ S, t.val x = 0)
    (hl : F.intersectionNumber d L = 0) : F.intersectionNumber d R = 0 := by
  obtain ⟨v, hv⟩ := hr.exists_residual_of_vanishing ht hz
  have h₁ := hf.intersection_nonneg ((R.homLine L).dense_nonzero hv)
  rw [intersectionNumber_homLine_right, hl] at h₁
  exact le_antisymm (by omega) (hf.intersection_nonneg hr.dense_nonzero)

/-- Adjunction forces a component with positive geometric genus to be smooth
of genus one. The section determines a positive normal power on this component. -/
theorem IsReducedSection.genus_one_of_zero_intersections (hr : R.IsReducedSection s S)
    (Y : CompactNormalization E S) (hg : 1 ≤ curveGenus Y.Source)
    (hf : F.IsNefOnCurves d) (hfr : 0 < F.intersectionNumber d R)
    (ht : t ≠ 0) (hz : ∀ x ∈ S, t.val x = 0)
    (hk : (canonicalLine E X).intersectionNumber d R = 0)
    (hl : L.intersectionNumber d R = 0) :
    R.intersectionNumber d R = 0 ∧ curveGenus Y.Source = 1 ∧
      IsSmoothHypersurface ℂ E S ∧
      ∃ k : ℕ, 0 < k ∧ (k : ℤ) ≤ F.intersectionNumber d L ∧
        (L.pullback Y.holomorphic).picardClass = (R.pullback Y.holomorphic).picardClass ^ k := by
  obtain ⟨k, hb, hp, hle, he⟩ := hr.exists_restriction_power Y hf hfr ht
  have hpos := hp hz
  have hn : R.intersectionNumber d R ≤ 0 := by
    by_contra! h
    exact (mul_pos (Int.natCast_pos.mpr hpos) h).not_ge (hle.trans_eq hl)
  have ha := arithmeticGenus_adjunction d hr.dense_nonzero
  have hi := Y.isNormalization.curveGenus_le_arithmeticGenus d hr
  have hs : R.intersectionNumber d R = 0 := by omega
  exact ⟨hs, by omega, (Y.isNormalization.arithmeticGenus_eq_curveGenus_iff d hr).mp
    (by omega), k, hpos, hb, he (by rw [hs, mul_zero, hl])⟩

end ComplexGeometry.LineCocycle
