module

public import ComplexGeometry.Surface.Elliptic.KodairaDimension.OrbifoldDegree
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Multiplicity lists of degree zero

The list is unordered. In the case of a rational base the parameter b
is the holomorphic Euler characteristic. For an elliptic base it is that
characteristic plus two. This is the arithmetic of the degree formula in
Compact Complex Surfaces, second edition, V.12.4.
-/

public section

namespace ComplexGeometry

variable {b : ℕ} {ms : List ℕ}

private theorem orb_cons (b m : ℕ) (ms : List ℕ) :
    orbifoldDegree b (m :: ms) = orbifoldDegree b ms + (1 - 1 / (m : ℚ)) := by
  simp [orbifoldDegree]
  ring

private theorem round_cons (b m n : ℕ) (ms : List ℕ) :
    roundedOrbifoldDegree b (m :: ms) n =
      roundedOrbifoldDegree b ms n + ⌊(n : ℚ) * (1 - 1 / (m : ℚ))⌋ := by
  simp [roundedOrbifoldDegree]
  ring

private theorem dvd_of_floor_exact (m n : ℕ) (hm : 2 ≤ m)
    (h : (⌊(n : ℚ) * (1 - 1 / (m : ℚ))⌋ : ℚ) = (n : ℚ) * (1 - 1 / (m : ℚ))) :
    m ∣ n := by
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hf : (n : ℚ) / m = (((n : ℤ) - ⌊(n : ℚ) * (1 - 1 / (m : ℚ))⌋ : ℤ) : ℚ) := by
    push_cast
    have hr : (n : ℚ) * (1 - 1 / (m : ℚ)) = (n : ℚ) - n / m := by ring
    conv at h => rhs; rw [hr]
    linarith
  have he : (n : ℚ) = (((m : ℤ) * ((n : ℤ) - ⌊(n : ℚ) * (1 - 1 / (m : ℚ))⌋) : ℤ) : ℚ) := by
    have he' := (div_eq_iff hm0).mp hf
    push_cast at he' ⊢
    linarith
  have hi : (m : ℤ) ∣ (n : ℤ) := by
    refine ⟨(n : ℤ) - ⌊(n : ℚ) * (1 - 1 / (m : ℚ))⌋, ?_⟩
    exact_mod_cast he
  exact_mod_cast hi

private theorem weight_half (m : ℕ) (hm : 2 ≤ m) :
    (1 : ℚ) / 2 ≤ 1 - 1 / (m : ℚ) := by
  have hp : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have hc : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have h : (1 : ℚ) / m ≤ 1 / 2 := by
    apply (div_le_div_iff₀ hp (by norm_num)).2
    linarith
  linarith

private theorem degree_length_bound (b : ℕ) (ms : List ℕ) (hm : ∀ m ∈ ms, 2 ≤ m) :
    (b : ℚ) - 2 + (ms.length : ℚ) / 2 ≤ orbifoldDegree b ms := by
  induction ms with
  | nil => simp [orbifoldDegree]
  | cons a xs ih =>
    rw [orb_cons]
    have ha := weight_half a (hm a (by simp))
    have hb := ih (fun m hx ↦ hm m (by simp [hx]))
    simp only [List.length_cons, Nat.cast_succ]
    linarith

private theorem member_of_twelve {m : ℕ} (hm : 2 ≤ m) (hd : m ∣ 12) :
    m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 ∨ m = 12 := by
  have hb : m ≤ 12 := Nat.le_of_dvd (by decide) hd
  interval_cases m <;> norm_num at *

/-- The six possibilities up to permutation, with no bound on the input list. -/
theorem orbifoldDegree_eq_zero_iff (hm : ∀ m ∈ ms, 2 ≤ m) :
    orbifoldDegree b ms = 0 ↔
      (b = 2 ∧ ms = []) ∨
      (b = 1 ∧ ms = [2, 2]) ∨
      (b = 0 ∧ (ms = [2, 2, 2, 2] ∨ ms.Perm [2, 3, 6] ∨
        ms.Perm [2, 4, 4] ∨ ms = [3, 3, 3])) := by
  constructor
  · intro hz
    have hbound := degree_length_bound b ms hm
    have hcountq : (2 : ℚ) * b + ms.length ≤ 4 := by linarith
    have hcount : 2 * b + ms.length ≤ 4 := by exact_mod_cast hcountq
    have hb : b ≤ 2 := by omega
    have hd := dvd_twelve_of_orbifoldDegree_eq_zero hm hz
    have hc : ∀ m ∈ ms, m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 ∨ m = 12 :=
      fun m hx ↦ member_of_twelve (hm m hx) (hd m hx)
    cases ms with
    | nil => interval_cases b <;> norm_num [orbifoldDegree] at *
    | cons a xs =>
      have ha := hc a (by simp)
      cases xs with
      | nil =>
        interval_cases b <;> rcases ha with rfl | rfl | rfl | rfl | rfl <;>
          norm_num [orbifoldDegree] at *
      | cons c ys =>
        have hc' := hc c (by simp)
        cases ys with
        | nil =>
          interval_cases b <;> rcases ha with rfl | rfl | rfl | rfl | rfl <;>
            rcases hc' with rfl | rfl | rfl | rfl | rfl <;>
            norm_num [orbifoldDegree] at *
        | cons d zs =>
          have hd' := hc d (by simp)
          cases zs with
          | nil =>
            have : b = 0 := by simp only [List.length_cons, List.length_nil] at hcount; omega
            subst b
            rcases ha with rfl | rfl | rfl | rfl | rfl <;>
              rcases hc' with rfl | rfl | rfl | rfl | rfl <;>
              rcases hd' with rfl | rfl | rfl | rfl | rfl <;>
              norm_num [orbifoldDegree, List.Perm] at * <;> decide
          | cons e ts =>
            have he := hc e (by simp)
            cases ts with
            | nil =>
              have : b = 0 := by simp only [List.length_cons, List.length_nil] at hcount; omega
              subst b
              have wa := weight_half a (hm a (by simp))
              have wc := weight_half c (hm c (by simp))
              have wd := weight_half d (hm d (by simp))
              have we := weight_half e (hm e (by simp))
              norm_num [orbifoldDegree] at hz
              simp only [one_div] at wa wc wd we
              have ea : (1 : ℚ) - (a : ℚ)⁻¹ = 1 / 2 := by linarith
              have ec : (1 : ℚ) - (c : ℚ)⁻¹ = 1 / 2 := by linarith
              have ed : (1 : ℚ) - (d : ℚ)⁻¹ = 1 / 2 := by linarith
              have ee : (1 : ℚ) - (e : ℚ)⁻¹ = 1 / 2 := by linarith
              have : a = 2 := by rcases ha with rfl | rfl | rfl | rfl | rfl <;> norm_num at *
              have : c = 2 := by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> norm_num at *
              have : d = 2 := by rcases hd' with rfl | rfl | rfl | rfl | rfl <;> norm_num at *
              have : e = 2 := by rcases he with rfl | rfl | rfl | rfl | rfl <;> norm_num at *
              simp_all
            | cons f us => simp at hcount; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h⟩)
    · norm_num [orbifoldDegree]
    · norm_num [orbifoldDegree]
    · rcases h with rfl | h | h | rfl
      · norm_num [orbifoldDegree]
      · have hs := (h.map (fun (m : ℕ) ↦ (1 : ℚ) - 1 / m)).sum_eq
        simp only [orbifoldDegree, hs]
        norm_num
      · have hs := (h.map (fun (m : ℕ) ↦ (1 : ℚ) - 1 / m)).sum_eq
        simp only [orbifoldDegree, hs]
        norm_num
      · norm_num [orbifoldDegree]

/-- Rounding is exact precisely when every multiplicity divides the degree. -/
theorem roundedOrbifoldDegree_eq_iff (b n : ℕ) (hm : ∀ m ∈ ms, 2 ≤ m) :
    (roundedOrbifoldDegree b ms n : ℚ) = n * orbifoldDegree b ms ↔ ∀ m ∈ ms, m ∣ n := by
  constructor
  · intro h
    induction ms with
    | nil => simp
    | cons a xs ih =>
      have hle := roundedOrbifoldDegree_le b xs n
      have hfloor := Int.floor_le ((n : ℚ) * (1 - 1 / (a : ℚ)))
      rw [round_cons, Int.cast_add, orb_cons, mul_add] at h
      have hfa : (⌊(n : ℚ) * (1 - 1 / (a : ℚ))⌋ : ℚ) =
          (n : ℚ) * (1 - 1 / (a : ℚ)) := by linarith
      have htail : (roundedOrbifoldDegree b xs n : ℚ) = n * orbifoldDegree b xs := by linarith
      have ha := dvd_of_floor_exact a n (hm a (by simp)) hfa
      have hxs := ih (fun m hx ↦ hm m (by simp [hx])) htail
      simpa [ha] using hxs
  · intro h
    exact roundedOrbifoldDegree_eq_of_dvd b ms n hm h

theorem roundedOrbifoldDegree_zero_iff_of_degree_zero (hm : ∀ m ∈ ms, 2 ≤ m)
    (hz : orbifoldDegree b ms = 0) (n : ℕ) :
    roundedOrbifoldDegree b ms n = 0 ↔ ∀ m ∈ ms, m ∣ n := by
  simpa [hz] using roundedOrbifoldDegree_eq_iff b n hm

/-- The total loss to rounding is at most the number of multiple fibres. -/
theorem orbifoldDegree_mul_sub_length_le (b : ℕ) (ms : List ℕ) (n : ℕ) :
    n * orbifoldDegree b ms - ms.length ≤ (roundedOrbifoldDegree b ms n : ℚ) := by
  induction ms with
  | nil => simp [roundedOrbifoldDegree, orbifoldDegree]
  | cons a xs ih =>
    rw [round_cons, Int.cast_add, orb_cons, mul_add, List.length_cons, Nat.cast_succ]
    linarith [Int.lt_floor_add_one ((n : ℚ) * (1 - 1 / (a : ℚ)))]

/-- Positivity is detected by eventual growth in every degree. -/
theorem orbifoldDegree_pos_iff :
    0 < orbifoldDegree b ms ↔
      ∀ B : ℤ, ∃ N : ℕ, ∀ n ≥ N, B < roundedOrbifoldDegree b ms n := by
  constructor
  · intro h B
    obtain ⟨N, hN⟩ := exists_nat_gt (((B : ℚ) + ms.length) / orbifoldDegree b ms)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h' := (div_lt_iff₀ h).mp (lt_of_lt_of_le hN (show (N : ℚ) ≤ n by exact_mod_cast hn))
    have h'' := orbifoldDegree_mul_sub_length_le b ms n
    exact_mod_cast (show (B : ℚ) < (roundedOrbifoldDegree b ms n : ℚ) by linarith)
  · intro H
    obtain ⟨N, hN⟩ := H 0
    have hp : 0 < (roundedOrbifoldDegree b ms N : ℚ) := by exact_mod_cast hN N le_rfl
    exact pos_of_mul_pos_right (hp.trans_le (roundedOrbifoldDegree_le b ms N)) (by positivity)

/-- The sign tests in the degree computation use all large n for the
positive case and a single degree, twelve, for the negative case. -/
theorem orbifoldDegree_eq_zero_iff_rounded (hm : ∀ m ∈ ms, 2 ≤ m) :
    orbifoldDegree b ms = 0 ↔
      (∀ n : ℕ, roundedOrbifoldDegree b ms n ≤ 0) ∧ roundedOrbifoldDegree b ms 12 = 0 := by
  constructor
  · intro hz
    refine ⟨fun n ↦ ?_, (roundedOrbifoldDegree_zero_iff_of_degree_zero hm hz 12).mpr
      (dvd_twelve_of_orbifoldDegree_eq_zero hm hz)⟩
    simpa [hz] using roundedOrbifoldDegree_le b ms n
  · rintro ⟨h, h₁₂⟩
    refine le_antisymm (not_lt.mp ?_) (not_lt.mp ?_)
    · intro hpos
      obtain ⟨N, hN⟩ := orbifoldDegree_pos_iff.mp hpos 0
      exact (h N).not_gt (hN N le_rfl)
    · intro hneg
      exact ((roundedOrbifoldDegree_twelve_neg_iff hm).mpr hneg).ne h₁₂

end ComplexGeometry
