module

public import ComplexGeometry.Curve.Degree.Basic
import ComplexGeometry.Curve.Point.Evaluation
import ComplexGeometry.Curve.RiemannRoch.EffectiveDegree
import ComplexGeometry.LineBundle.Section.Compact
import ComplexGeometry.Curve.Divisor.ZeroDivisorOperations

/-!
# A section of a degree-one line on a compact connected curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

namespace LineCocycle

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {ι : Type*} {L : LineCocycle ℂ B ι} {s : L.sections} {b : B}

theorem isPointSection_of_degree_one (hd : L.degree = 1) (hs : s ≠ 0) (hz : s.val b = 0) :
    IsPointSection s b := by
  classical
  have hn : L.zeroDivisor s hs b ≠ 0 := by
    change b ∈ Function.support (L.zeroDivisor s hs)
    rw [L.support_zeroDivisor]
    exact hz
  have hp : 1 ≤ L.zeroDivisor s hs b :=
    lt_of_le_of_ne (L.zeroDivisor_nonneg hs b) hn.symm
  have he : Function.locallyFinsuppWithin.single b (1 : ℤ) = L.zeroDivisor s hs := by
    apply CurveDivisor.eq_of_le_of_degree_eq
    · intro x
      by_cases hx : x = b
      · subst x
        simpa using hp
      · simpa [hx] using L.zeroDivisor_nonneg hs x
    rw [CurveDivisor.degree_single,degree_zeroDivisor hs,hd]
  constructor
  · have he' : (L.vanishingOrder s b).toNat = 1 := by
      have hh := DFunLike.congr_fun he b
      simpa [zeroDivisor_apply] using hh.symm
    rw [← ENat.natCast_toNat (L.vanishingOrder_ne_top hs b),he',Nat.cast_one]
  intro y hy h
  have hm : y ∈ Function.support (L.zeroDivisor s hs) := by
    rw [L.support_zeroDivisor]
    exact h
  rw [← he] at hm
  simp [hy] at hm

omit [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B] in
theorem exists_nonzero_vanishing_of_one_lt_finrank (h : 1 < finrank ℂ L.sections) (b : B) :
    ∃ s : L.sections, s ≠ 0 ∧ s.val b = 0 := by
  by_contra! hn
  have he : Injective (L.evaluate b) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro t ht
    exact Classical.byContradiction fun ht' ↦ hn t ht' ht
  exact h.not_ge (by simpa using LinearMap.finrank_le_finrank_of_injective he)

theorem exists_avoiding_of_one_lt_finrank (h : 1 < finrank ℂ L.sections)
    (hs : IsPointSection s b) : ∃ t : L.sections, t.val b ≠ 0 := by
  by_contra! hn
  have he : L.evaluate b = 0 := LinearMap.ext hn
  have hh := hs.finrank_eq_add L
  rw [he,LinearMap.range_zero,finrank_bot,add_zero] at hh
  have ho : finrank ℂ (L.Hom L) = 1 := (L.dualTensor.finrank_eq).trans
    (isTrivial_trivial ℂ B).finrank_eq_one
  exact h.ne ((hh.trans ho).symm)

theorem finrank_eq_two_of_degree_one (hd : L.degree = 1) (h : 1 < finrank ℂ L.sections) :
    finrank ℂ L.sections = 2 := by
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  obtain ⟨a,ha,hz⟩ := exists_nonzero_vanishing_of_one_lt_finrank h b
  have hp := isPointSection_of_degree_one hd ha hz
  obtain ⟨t,ht⟩ := exists_avoiding_of_one_lt_finrank h hp
  rw [hp.finrank_eq_succ ht]
  have ho : finrank ℂ (L.Hom L) = 1 := (L.dualTensor.finrank_eq).trans
    (isTrivial_trivial ℂ B).finrank_eq_one
  rw [ho]

end LineCocycle

end ComplexGeometry
