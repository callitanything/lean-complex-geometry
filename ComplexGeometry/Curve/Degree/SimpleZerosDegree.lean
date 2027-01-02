module

import ComplexGeometry.AnalyticSet.Regular.SimpleEquation
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet
public import ComplexGeometry.Curve.Degree.Basic
import ComplexGeometry.Curve.RiemannRoch.EffectiveDegree
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import ComplexGeometry.Curve.Divisor.ZeroDivisorOperations

/-!
# The degree of a line with a section having only simple zeros
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

namespace LineCocycle

variable {B : Type} {ι : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {L : LineCocycle ℂ B ι} {s : L.sections} {b : B}

theorem vanishingOrder_one_iff_differential (hz : s.val b = 0) :
    L.vanishingOrder s b = 1 ↔ sectionDifferential s b 1 ≠ 0 := by
  have he : L.coeff s.val (L.indexAt b) b = 0 := (L.coeff_indexAt s.val b).trans hz
  have h : L.vanishingOrder s b = 1 ↔ Surjective (sectionDifferential s b) :=
    curveOrderAt_eq_one_iff_surjective (L.mem_sections_iff_at_index.mp s.property b) he
  rw [h,LinearMap.surjective_iff_ne_zero]
  refine ⟨fun h hn ↦ h ?_,fun h hn ↦ h (DFunLike.congr_fun hn 1)⟩
  apply LinearMap.ext
  intro z
  change sectionDifferential s b z = 0
  simpa only [smul_eq_mul,mul_one,hn,mul_zero] using (sectionDifferential s b).map_smul z (1 : ℂ)

theorem IsPointSection.differential_ne_zero (h : IsPointSection s b) :
    sectionDifferential s b 1 ≠ 0 :=
  (vanishingOrder_one_iff_differential h.at_point).mp h.simple

theorem ne_zero_of_differential (h : sectionDifferential s b 1 ≠ 0) : s ≠ 0 := by
  intro hs
  have ho := (vanishingOrder_one_iff_differential (s := s)
    (b := b) (by rw [hs]; rfl)).mpr h
  have ht : L.vanishingOrder s b = ⊤ := (L.vanishingOrder_eq_top s).mpr
    (Eventually.of_forall fun x ↦ congrFun (congrArg Subtype.val hs) x)
  rw [ht] at ho
  simp at ho

variable [T2Space B] [ConnectedSpace B] [CompactSpace B]

theorem degree_eq_ncard_of_simple (hs : s ≠ 0)
    (hd : ∀ x, s.val x = 0 → sectionDifferential s x 1 ≠ 0) :
    L.degree = ({x | s.val x = 0}.ncard : ℤ) := by
  classical
  let T := (L.finite_zeroSet hs).toFinset
  rw [← degree_zeroDivisor hs]
  have he : CurveDivisor.degree (L.zeroDivisor s hs) = ∑ x ∈ T, L.zeroDivisor s hs x := by
    apply finsum_eq_sum_of_support_subset
    rw [L.support_zeroDivisor]
    exact fun x hx ↦ (L.finite_zeroSet hs).mem_toFinset.mpr hx
  rw [he]
  have h₁ (x : B) (hx : x ∈ T) : L.zeroDivisor s hs x = 1 := by
    have hz : s.val x = 0 := (L.finite_zeroSet hs).mem_toFinset.mp hx
    rw [zeroDivisor_apply, (vanishingOrder_one_iff_differential hz).mpr (hd x hz)]
    simp
  rw [Finset.sum_congr rfl h₁,Finset.sum_const,nsmul_eq_mul,mul_one,
    ncard_eq_toFinset_card _ (L.finite_zeroSet hs)]

theorem eq_zero_of_degree_zero_at (hd : L.degree = 0) (hz : s.val b = 0) : s = 0 := by
  by_contra hn
  have hD : 0 = L.zeroDivisor s hn := by
    apply CurveDivisor.eq_of_le_of_degree_eq (L.zeroDivisor_nonneg hn)
    rw [degree_zeroDivisor hn,hd]
    simp
  have hm : b ∈ Function.support (L.zeroDivisor s hn) := by
    rw [L.support_zeroDivisor]
    exact hz
  simp [← hD] at hm

theorem cross_values_of_degree_zero (hd : L.degree = 0) (s t : L.sections) (b c : B) :
    s.val b * t.val c = t.val b * s.val c := by
  have h : s.val b • t - t.val b • s = 0 := by
    apply eq_zero_of_degree_zero_at (b := b) hd
    change s.val b * t.val b - t.val b * s.val b = 0
    ring
  exact sub_eq_zero.mp (congrFun (congrArg Subtype.val h) c)

end LineCocycle

end ComplexGeometry
