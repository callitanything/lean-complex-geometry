module

public import ComplexGeometry.LineBundle.NonpositiveDegree
public import ComplexGeometry.LineBundle.RiemannRoch
public import ComplexGeometry.LineBundle.PointEvaluation

/-!
# Bounds on sections of a line of any degree

Subtract a single point at a time for the upper bound. The lower bound
comes from Riemann–Roch. For analytic genus zero both are sharp.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open Module

namespace ComplexGeometry.LineCocycle

variable {B : Type} {ι κ : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  {L : LineCocycle ℂ B ι} {K : LineCocycle ℂ B κ}
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B] {s : L.sections} {b : B}

theorem IsPointSection.finrank_le_homLine_add_one (h : IsPointSection s b)
    (K : LineCocycle ℂ B κ) :
    finrank ℂ K.sections ≤ finrank ℂ (L.homLine K).sections + 1 := by
  rw [h.finrank_eq_add K]
  have hr := (LinearMap.range (K.evaluate b)).finrank_le
  rw [Module.finrank_self] at hr
  exact Nat.add_le_add_left hr _

theorem finrank_le_degree_add_one (L : LineCocycle ℂ B ι) :
    finrank ℂ L.sections ≤ (L.degree + 1).toNat := by
  have hbound : ∀ n : ℕ, ∀ {J : Type _} (N : LineCocycle ℂ B J),
      (N.degree + 1).toNat ≤ n → finrank ℂ N.sections ≤ n := by
    intro n
    induction n with
    | zero =>
      intro J N hn
      have hd : N.degree < 0 := by
        have hh : N.degree + 1 ≤ 0 := Int.toNat_le.mp hn
        omega
      simp [finrank_eq_zero_of_degree_neg hd]
    | succ n ih =>
      intro J N hn
      by_cases hneg : N.degree < 0
      · simp [finrank_eq_zero_of_degree_neg hneg]
      · obtain ⟨b⟩ := (inferInstance : Nonempty B)
        let P := CurveDivisor.line (CurveDivisor.point b)
        let u := CurveDivisor.canonicalSection (CurveDivisor.point b) (CurveDivisor.point_nonneg b)
        have hu : IsPointSection u b := CurveDivisor.isPointSection b
        have hp : P.degree = 1 := hu.degree_eq_one
        have he : (P.homLine N).degree + 1 = N.degree := by
          rw [degree_homLine, hp]
          omega
        have hle : ((P.homLine N).degree + 1).toNat ≤ n := by
          rw [he]
          apply Int.toNat_le.mpr
          have hh : N.degree + 1 ≤ (n + 1 : ℕ) := Int.toNat_le.mp hn
          omega
        have hh := ih (P.homLine N) hle
        have hr := hu.finrank_le_homLine_add_one N
        change finrank ℂ N.sections ≤ finrank ℂ (P.homLine N).sections + 1 at hr
        omega
  exact hbound (L.degree + 1).toNat L le_rfl

theorem finrank_bounds (L : LineCocycle ℂ B ι) :
    (L.degree + 1 - curveGenus B).toNat ≤ finrank ℂ L.sections ∧
      finrank ℂ L.sections ≤ (L.degree + 1).toNat := by
  exact ⟨Int.toNat_le.mpr L.degree_add_one_sub_genus_le_finrank,
    finrank_le_degree_add_one L⟩

theorem finrank_of_genus_zero (L : LineCocycle ℂ B ι) (hg : curveGenus B = 0) :
    finrank ℂ L.sections = (L.degree + 1).toNat := by
  have hb := finrank_bounds L
  have hlo : (L.degree + 1).toNat ≤ finrank ℂ L.sections := by
    simpa [hg] using hb.1
  exact le_antisymm hb.2 hlo

theorem isTrivial_iff_degree_eq_zero_of_genus_zero (hg : curveGenus B = 0) :
    L.IsTrivial ↔ L.degree = 0 := by
  constructor
  · intro h
    exact h.degree_eq_zero
  · intro h
    have hs : ∃ s : L.sections, s ≠ 0 := L.exists_section_of_genus_le_degree (by rw [hg, h]; norm_num)
    obtain ⟨s, hs⟩ := hs
    exact isTrivial_of_degree_zero h hs

theorem picardClass_eq_iff_degree_eq_of_genus_zero (hg : curveGenus B = 0) :
    L.picardClass = K.picardClass ↔ L.degree = K.degree := by
  constructor
  · exact degree_eq_of_picardClass
  · intro he
    have hd : (L.homLine K).degree = 0 := by rw [degree_homLine, he, sub_self]
    have ht : (L.homLine K).IsTrivial := (isTrivial_iff_degree_eq_zero_of_genus_zero hg).mpr hd
    have hc := (picardClass_eq_one_iff (L.homLine K)).mpr ht
    rw [homLine, picardClass_tensor, picardClass_dual, inv_mul_eq_one] at hc
    exact hc

end ComplexGeometry.LineCocycle
