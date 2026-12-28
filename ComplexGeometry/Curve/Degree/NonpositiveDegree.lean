module

public import ComplexGeometry.Curve.Degree.Basic
public import ComplexGeometry.Curve.RiemannRoch.EffectiveDegree
import ComplexGeometry.LineBundle.Section.Compact

/-!
# Sections of lines of nonpositive degree

A nonzero section has effective zero divisor. If the degree vanishes
there are no zeros, so the section itself trivializes the line.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology Classical
open Module

namespace ComplexGeometry.LineCocycle

variable {B : Type} {ι κ : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  {L : LineCocycle ℂ B ι} {K : LineCocycle ℂ B κ}
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B] {s : L.sections}

theorem degree_nonneg_of_section (hs : s ≠ 0) : 0 ≤ L.degree := by
  rw [← degree_zeroDivisor hs]
  exact CurveDivisor.degree_nonneg (L.zeroDivisor_nonneg hs)

theorem sections_eq_bot_of_degree_neg (hd : L.degree < 0) : L.sections = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro t ht
  by_contra hn
  have hne : (⟨t, ht⟩ : L.sections) ≠ 0 := by
    intro he
    exact hn (congrArg Subtype.val he)
  have hnonneg := degree_nonneg_of_section hne
  omega

theorem finrank_eq_zero_of_degree_neg (hd : L.degree < 0) :
    finrank ℂ L.sections = 0 := by
  rw [sections_eq_bot_of_degree_neg hd, finrank_bot]

theorem nowhere_zero_of_degree_zero (hd : L.degree = 0) (hs : s ≠ 0) :
    ∀ b, s.val b ≠ 0 := by
  have hz : L.zeroDivisor s hs = 0 := by
    apply (CurveDivisor.degree_eq_zero_iff (L.zeroDivisor_nonneg hs)).mp
    rw [degree_zeroDivisor hs, hd]
  intro b hb
  have hmem : b ∈ Function.support (L.zeroDivisor s hs) := by
    rw [L.support_zeroDivisor hs]
    exact hb
  rw [hz] at hmem
  exact hmem (by simp)

theorem isTrivial_of_degree_zero (hd : L.degree = 0) (hs : s ≠ 0) : L.IsTrivial := by
  exact ⟨s, nowhere_zero_of_degree_zero hd hs⟩

theorem finrank_of_degree_zero (hd : L.degree = 0) :
    finrank ℂ L.sections = if L.IsTrivial then 1 else 0 := by
  split
  · exact IsTrivial.finrank_eq_one ‹_›
  · have hb : L.sections = ⊥ := by
      apply (Submodule.eq_bot_iff _).mpr
      intro t ht
      by_contra hn
      have hne : (⟨t, ht⟩ : L.sections) ≠ 0 := by
        intro he
        exact hn (congrArg Subtype.val he)
      exact ‹¬ L.IsTrivial› (isTrivial_of_degree_zero hd hne)
    rw [hb, finrank_bot]

theorem IsTorsion.degree_eq_zero (ht : L.IsTorsion) : L.degree = 0 := by
  obtain ⟨n, hn, ht⟩ := ht
  have he := ht.degree_eq_zero
  rw [degree_power] at he
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast Nat.ne_of_gt hn)

end ComplexGeometry.LineCocycle
