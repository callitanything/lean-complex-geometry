module

import ComplexGeometry.Surface.Intersection.StripComponent
public import ComplexGeometry.Surface.Normalization.CompactNormalization
import ComplexGeometry.Surface.Normalization.Genus
import ComplexGeometry.Curve.Degree.NonpositiveDegree
import ComplexGeometry.LineBundle.Picard.Pullback
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.LineBundle.Picard.Order

/-!
# Equality after restricting the residual section to the normalization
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

/-- The residual section restricts nontrivially. Equality of the degrees therefore
identifies the restriction of the original bundle with a normal power. -/
theorem IsReducedSection.exists_restriction_power (hr : R.IsReducedSection s S)
    (Y : CompactNormalization E S)
    (hf : F.IsNefOnCurves d) (hfr : 0 < F.intersectionNumber d R) (ht : t ≠ 0) :
    ∃ k : ℕ, (k : ℤ) ≤ F.intersectionNumber d L ∧
      ((∀ x ∈ S, t.val x = 0) → 0 < k) ∧
      (k : ℤ) * R.intersectionNumber d R ≤ L.intersectionNumber d R ∧
      ((k : ℤ) * R.intersectionNumber d R = L.intersectionNumber d R →
        (L.pullback Y.holomorphic).picardClass = (R.pullback Y.holomorphic).picardClass ^ k) := by
  obtain ⟨k, hk, hpos, j, A, v, ⟨x, hx, hv⟩, he⟩ := hr.exists_strip_component hf hfr ht
  rw [← Y.isNormalization.range_eq] at hx
  obtain ⟨y, rfl⟩ := hx
  have hw : A.pullbackSections Y.holomorphic v ≠ 0 :=
    fun h ↦ hv (congrFun (congrArg Subtype.val h) y)
  have hd := degree_nonneg_of_section hw
  have hdeg : L.intersectionNumber d R = (k : ℤ) * R.intersectionNumber d R +
      (A.pullback Y.holomorphic).degree := by
    have hh : L.picardClass = ((R.power k).tensor A).picardClass := by
      rw [picardClass_tensor, picardClass_power, zpow_natCast, he]
    obtain ⟨e⟩ := (picardClass_eq_iff _ _).mp hh
    rw [e.intersectionNumber_left, intersectionNumber_tensor_left,
      intersectionNumber_power_left, Y.isNormalization.intersectionNumber_eq_degree d hr A]
  refine ⟨k, hk, hpos, by omega, fun h ↦ ?_⟩
  have hz := isTrivial_of_degree_zero (by omega : (A.pullback Y.holomorphic).degree = 0) hw
  have hq := congrArg (PicardGroup.pullback Y.holomorphic) he
  simpa only [map_mul, map_pow, PicardGroup.pullback_picardClass,
    (picardClass_eq_one_iff _).mpr hz, mul_one] using hq

end ComplexGeometry.LineCocycle
