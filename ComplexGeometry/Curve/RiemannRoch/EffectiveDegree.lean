module

public import ComplexGeometry.Curve.Divisor.DivisorDegree

/-!
# Degree detects the zero effective divisor

A coefficient of an effective divisor is bounded by its degree.
Consequently every strict increase of divisors raises the degree.
-/

public section

open Function Set
open scoped Classical

namespace ComplexGeometry.CurveDivisor

variable {B : Type*} [TopologicalSpace B] [CompactSpace B]
  {D D' : Function.locallyFinsupp B ℤ}

theorem degree_mono : Monotone (degree (B := B)) := by
  intro D D' hle
  have h := degree_nonneg (sub_nonneg.mpr hle)
  rw [map_sub] at h
  exact sub_nonneg.mp h

theorem coeff_le_degree (hD : 0 ≤ D) (b : B) : D b ≤ degree D := by
  have hsingle : Function.locallyFinsuppWithin.single b (D b) ≤ D := by
    intro x
    by_cases hx : x = b
    · subst x
      simp [Function.locallyFinsuppWithin.single_apply]
    · simpa [Function.locallyFinsuppWithin.single_apply, hx] using hD x
  simpa only [degree_single] using degree_mono hsingle

theorem degree_eq_zero_iff (hD : 0 ≤ D) : degree D = 0 ↔ D = 0 := by
  constructor
  · intro hdeg
    ext b
    have hle := coeff_le_degree hD b
    rw [hdeg] at hle
    exact le_antisymm hle (hD b)
  · rintro rfl
    exact map_zero _

theorem degree_strictMono : StrictMono (degree (B := B)) := by
  intro D D' hlt
  have hnonneg : 0 ≤ D' - D := sub_nonneg.mpr hlt.le
  have hne : degree (D' - D) ≠ 0 := by
    intro he
    have hz := (degree_eq_zero_iff hnonneg).mp he
    exact (ne_of_lt hlt) (sub_eq_zero.mp hz).symm
  have hpos : 0 < degree (D' - D) := lt_of_le_of_ne (degree_nonneg hnonneg) (Ne.symm hne)
  rw [map_sub] at hpos
  exact sub_pos.mp hpos

theorem eq_of_le_of_degree_eq (hle : D ≤ D') (hd : degree D = degree D') : D = D' := by
  have hnonneg : 0 ≤ D' - D := sub_nonneg.mpr hle
  have hzero : degree (D' - D) = 0 := by rw [map_sub, hd, sub_self]
  exact (sub_eq_zero.mp ((degree_eq_zero_iff hnonneg).mp hzero)).symm

end ComplexGeometry.CurveDivisor
