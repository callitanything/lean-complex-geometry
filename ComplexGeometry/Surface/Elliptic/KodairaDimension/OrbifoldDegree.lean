module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The degree calculation for elliptic fibrations

For a base of genus g and a nonnegative holomorphic Euler characteristic χ,
write b = χ + 2g. The multiple fibers contribute weights 1 - 1/m. These
are the rational degree and the rounded degrees occurring in the canonical
bundle formula. The following numerical results apply to arbitrary lists
of multiplicities, including the empty list.

See Barth, Hulek, Peters and Van de Ven, Compact Complex Surfaces, second
edition, V.12.4–5. The calculation uses the degree formula, independently
of the printed enumeration on page 214. It makes no assertion that any given
list is realized by a surface.
-/

public section

namespace ComplexGeometry

/-- Rational degree with integral contribution b - 2. -/
@[expose] def orbifoldDegree (b : ℕ) (ms : List ℕ) : ℚ :=
  (b : ℚ) - 2 + (ms.map fun (m : ℕ) ↦ 1 - 1 / (m : ℚ)).sum

/-- Integral degree in degree n, rounding each contribution separately. -/
@[expose] def roundedOrbifoldDegree (b : ℕ) (ms : List ℕ) (n : ℕ) : ℤ :=
  (n : ℤ) * ((b : ℤ) - 2) + (ms.map fun (m : ℕ) ↦ ⌊(n : ℚ) * (1 - 1 / (m : ℚ))⌋).sum

variable {b : ℕ} {ms : List ℕ}

theorem roundedOrbifoldDegree_le (b : ℕ) (ms : List ℕ) (n : ℕ) :
    (roundedOrbifoldDegree b ms n : ℚ) ≤ n * orbifoldDegree b ms := by
  induction ms with
  | nil => simp [roundedOrbifoldDegree, orbifoldDegree]
  | cons m ms ih =>
    simp [roundedOrbifoldDegree, orbifoldDegree] at *
    have h := Int.floor_le ((n : ℚ) * (1 - 1 / (m : ℚ)))
    simp only [one_div] at h
    linarith

theorem roundedOrbifoldDegree_eq_of_dvd (b : ℕ) (ms : List ℕ) (n : ℕ)
    (hm : ∀ m ∈ ms, 2 ≤ m) (hd : ∀ m ∈ ms, m ∣ n) :
    (roundedOrbifoldDegree b ms n : ℚ) = n * orbifoldDegree b ms := by
  have hf (m : ℕ) (hm : 2 ≤ m) (hd : m ∣ n) :
      (⌊(n : ℚ) * (1 - 1 / (m : ℚ))⌋ : ℚ) =
        (n : ℚ) * (1 - 1 / (m : ℚ)) := by
    obtain ⟨k, rfl⟩ := hd
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have heq : ((m * k : ℕ) : ℚ) * (1 - 1 / (m : ℚ)) =
        (((m : ℤ) * k - k : ℤ) : ℚ) := by
      push_cast
      field_simp
    rw [heq, Int.floor_intCast]
  induction ms with
  | nil => simp [roundedOrbifoldDegree, orbifoldDegree]
  | cons m ms ih =>
    have hm' : 2 ≤ m := hm m (by simp)
    have hd' : m ∣ n := hd m (by simp)
    have ih' := ih (fun a ha ↦ hm a (by simp [ha])) (fun a ha ↦ hd a (by simp [ha]))
    have h := hf m hm' hd'
    simp [roundedOrbifoldDegree, orbifoldDegree] at *
    linarith

private def orbWeight (m : ℕ) : ℚ := 1 - 1 / (m : ℚ)

private def lowerWeight (m : ℕ) : ℚ :=
  if m < 3 then 1 / 2 else if m < 4 then 2 / 3 else if m < 6 then 3 / 4 else 5 / 6

private theorem reciprocal_bound {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    (1 : ℚ) / m ≤ 1 / k := by
  have hmp : (0 : ℚ) < m := by exact_mod_cast (lt_of_lt_of_le hk hkm)
  have hkp : (0 : ℚ) < k := by exact_mod_cast hk
  apply (div_le_div_iff₀ hmp hkp).2
  simpa only [one_mul] using (show (k : ℚ) ≤ m by exact_mod_cast hkm)

private theorem weight_bound (m : ℕ) (hm : 2 ≤ m) :
    1 / 2 ≤ orbWeight m ∧ orbWeight m < 1 ∧ lowerWeight m ≤ orbWeight m := by
  have hb := reciprocal_bound (m := m) (k := 2) (by decide) hm
  have hp : (0 : ℚ) < 1 / m := by positivity
  have h3 := reciprocal_bound (m := m) (k := 3) (by decide)
  have h4 := reciprocal_bound (m := m) (k := 4) (by decide)
  have h6 := reciprocal_bound (m := m) (k := 6) (by decide)
  norm_num at hb h3 h4 h6
  unfold lowerWeight orbWeight
  simp only [one_div] at hp ⊢
  split_ifs with a b c
  all_goals try have h₃ := h3 (by omega)
  all_goals try have h₄ := h4 (by omega)
  all_goals try have h₆ := h6 (by omega)
  all_goals repeat' constructor
  all_goals norm_num at *
  all_goals linarith

private theorem lower_at_least_three (m : ℕ) (hm : 3 ≤ m) :
    (2 : ℚ) / 3 ≤ lowerWeight m := by
  unfold lowerWeight
  split_ifs <;> norm_num at *
  omega

private theorem lower_at_least_four (m : ℕ) (hm : 4 ≤ m) :
    (3 : ℚ) / 4 ≤ lowerWeight m := by
  unfold lowerWeight
  split_ifs <;> norm_num at *
  all_goals omega

private theorem lower_at_least_six (m : ℕ) (hm : 6 ≤ m) :
    (5 : ℚ) / 6 ≤ lowerWeight m := by
  unfold lowerWeight
  split_ifs <;> norm_num at *
  all_goals omega

private theorem weight_below_six (m : ℕ) (hm : 2 ≤ m) (h6 : m < 6) :
    orbWeight m < (5 : ℚ) / 6 := by
  have hmpos : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlt : (m : ℚ) < 6 := by exact_mod_cast h6
  have hr : (1 : ℚ) / 6 < 1 / (m : ℚ) := by
    apply (div_lt_div_iff₀ (by norm_num) hmpos).2
    linarith
  unfold orbWeight
  linarith

/-- The ordered case reduces to the smallest two multiplicities. -/
private theorem lower_triple_ordered (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hab : a ≤ b) (hbc : b ≤ c)
    (h : 2 ≤ orbWeight a + orbWeight b + orbWeight c) :
    2 ≤ lowerWeight a + lowerWeight b + lowerWeight c := by
  by_cases h3 : 3 ≤ a
  · have wa := lower_at_least_three a h3
    have wb := lower_at_least_three b (by omega)
    have wc := lower_at_least_three c (by omega)
    linarith
  · have ha2 : a = 2 := by omega
    subst a
    by_cases hb2 : b = 2
    · subst b
      have wc := (weight_bound c hc).2.1
      change (1 : ℚ) - 1 / (c : ℚ) < 1 at wc
      simp only [one_div] at wc
      norm_num [orbWeight] at h
      linarith
    · by_cases hb3 : b = 3
      · subst b
        have hc6 : 6 ≤ c := by
          by_contra hn
          have wc := weight_below_six c hc (by omega)
          change (1 : ℚ) - 1 / (c : ℚ) < 5 / 6 at wc
          simp only [one_div] at wc
          norm_num [orbWeight] at h
          linarith
        have wc := lower_at_least_six c hc6
        have ha : lowerWeight 2 = 1 / 2 := by norm_num [lowerWeight]
        have hb : lowerWeight 3 = 2 / 3 := by norm_num [lowerWeight]
        rw [ha, hb]
        linarith
      · have hb4 : 4 ≤ b := by omega
        have wb := lower_at_least_four b hb4
        have wc := lower_at_least_four c (by omega)
        have ha : lowerWeight 2 = 1 / 2 := by norm_num [lowerWeight]
        rw [ha]
        linarith

private theorem lower_triple (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : 2 ≤ orbWeight a + orbWeight b + orbWeight c) :
    2 ≤ lowerWeight a + lowerWeight b + lowerWeight c := by
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · exact lower_triple_ordered a b c ha hb hc hab hbc h
    · by_cases hac : a ≤ c
      · have hs := lower_triple_ordered a c b ha hc hb hac (by omega) (by linarith)
        linarith
      · have hs := lower_triple_ordered c a b hc ha hb (by omega) hab (by linarith)
        linarith
  · by_cases hac : a ≤ c
    · have hs := lower_triple_ordered b a c hb ha hc (by omega) hac (by linarith)
      linarith
    · by_cases hbc : b ≤ c
      · have hs := lower_triple_ordered b c a hb hc ha hbc (by omega) (by linarith)
        linarith
      · have hs := lower_triple_ordered c b a hc hb ha (by omega) (by omega) (by linarith)
        linarith

private def lowerDegree (b : ℕ) (ms : List ℕ) : ℚ :=
  (b : ℚ) - 2 + (ms.map lowerWeight).sum

private theorem orb_nil (b : ℕ) : orbifoldDegree b [] = (b : ℚ) - 2 := by
  simp [orbifoldDegree]

private theorem orb_cons (b m : ℕ) (ms : List ℕ) :
    orbifoldDegree b (m :: ms) = orbifoldDegree b ms + orbWeight m := by
  simp [orbifoldDegree, orbWeight]
  ring

private theorem lower_nil (b : ℕ) : lowerDegree b [] = (b : ℚ) - 2 := by
  simp [lowerDegree]

private theorem lower_cons (b m : ℕ) (ms : List ℕ) :
    lowerDegree b (m :: ms) = lowerDegree b ms + lowerWeight m := by
  simp [lowerDegree]
  ring

private theorem lower_min (m : ℕ) : (1 : ℚ) / 2 ≤ lowerWeight m := by
  unfold lowerWeight
  split_ifs <;> norm_num

private theorem lower_sum_nonneg (ms : List ℕ) :
    0 ≤ (ms.map lowerWeight).sum := by
  induction ms with
  | nil => simp
  | cons a xs ih =>
    have ha := lower_min a
    simp only [List.map_cons, List.sum_cons]
    linarith

private theorem lower_degree_nonneg (b : ℕ) (ms : List ℕ)
    (hm : ∀ m ∈ ms, 2 ≤ m) (h : 0 ≤ orbifoldDegree b ms) :
    0 ≤ lowerDegree b ms := by
  cases b with
  | zero =>
    cases ms with
    | nil => norm_num [orbifoldDegree] at h
    | cons a xs =>
      have ha := hm a (by simp)
      have wa := weight_bound a ha
      cases xs with
      | nil => rw [orb_cons, orb_nil] at h; norm_num at h; linarith [wa.2.1]
      | cons b ys =>
        have hb := hm b (by simp)
        have wb := weight_bound b hb
        cases ys with
        | nil => rw [orb_cons, orb_cons, orb_nil] at h; norm_num at h; linarith [wa.2.1, wb.2.1]
        | cons c zs =>
          have hc := hm c (by simp)
          cases zs with
          | nil =>
            rw [orb_cons, orb_cons, orb_cons, orb_nil] at h
            rw [lower_cons, lower_cons, lower_cons, lower_nil]
            norm_num at h ⊢
            linarith [lower_triple a b c ha hb hc (by linarith)]
          | cons d ts =>
            have ht := lower_sum_nonneg ts
            simp only [lowerDegree, List.map_cons, List.sum_cons, Nat.cast_zero]
            linarith [lower_min a, lower_min b, lower_min c, lower_min d]
  | succ b =>
    cases b with
    | zero =>
      cases ms with
      | nil => norm_num [orbifoldDegree] at h
      | cons a xs =>
        have ha := hm a (by simp)
        have wa := weight_bound a ha
        cases xs with
        | nil => rw [orb_cons, orb_nil] at h; norm_num at h; linarith [wa.2.1]
        | cons c ts =>
          have ht := lower_sum_nonneg ts
          norm_num only [lowerDegree, List.map_cons, List.sum_cons, Nat.cast_one, Nat.cast_zero, zero_add]
          linarith [lower_min a, lower_min c]
    | succ b =>
      have ht := lower_sum_nonneg ms
      simp only [lowerDegree, Nat.cast_succ]
      have : (0 : ℚ) ≤ b := by positivity
      linarith

private theorem lower_degree_le (b : ℕ) (ms : List ℕ)
    (hm : ∀ m ∈ ms, 2 ≤ m) : lowerDegree b ms ≤ orbifoldDegree b ms := by
  induction ms with
  | nil => simp [lower_nil, orb_nil]
  | cons a xs ih =>
    rw [lower_cons, orb_cons]
    have ha := (weight_bound a (hm a (by simp))).2.2
    have hb := ih (fun m hx ↦ hm m (by simp [hx]))
    linarith

private theorem reciprocal_strict {m k : ℕ} (hk : 0 < k) (hkm : k < m) :
    (1 : ℚ) / m < 1 / k := by
  have hmp : (0 : ℚ) < m := by exact_mod_cast (lt_trans hk hkm)
  have hkp : (0 : ℚ) < k := by exact_mod_cast hk
  apply (div_lt_div_iff₀ hmp hkp).2
  simpa only [one_mul] using (show (k : ℚ) < m by exact_mod_cast hkm)

private theorem dvd_of_weight_eq (m : ℕ) (hm : 2 ≤ m)
    (h : lowerWeight m = orbWeight m) : m ∣ 12 := by
  by_cases h2 : m < 3
  · have : m = 2 := by omega
    subst m; decide
  by_cases h3 : m < 4
  · have : m = 3 := by omega
    subst m; decide
  by_cases h6 : m < 6
  · have : m = 4 ∨ m = 5 := by omega
    rcases this with rfl | rfl <;> norm_num [lowerWeight, orbWeight] at *
  · have hm6 : 6 ≤ m := by omega
    have : m = 6 := by
      by_contra hne
      have hs := reciprocal_strict (m := m) (k := 6) (by decide) (by omega)
      norm_num at hs
      simp [lowerWeight, orbWeight, h2, h3, h6] at h
      linarith
    subst m; decide

private theorem weights_eq_of_degree_eq (b : ℕ) (ms : List ℕ)
    (hm : ∀ m ∈ ms, 2 ≤ m) (h : lowerDegree b ms = orbifoldDegree b ms) :
    ∀ m ∈ ms, lowerWeight m = orbWeight m := by
  induction ms with
  | nil => simp
  | cons a xs ih =>
    have ha := (weight_bound a (hm a (by simp))).2.2
    have hm' : ∀ m ∈ xs, 2 ≤ m := fun m hx ↦ hm m (by simp [hx])
    have hb := lower_degree_le b xs hm'
    rw [lower_cons, orb_cons] at h
    have heqa : lowerWeight a = orbWeight a := by linarith
    have heqx : lowerDegree b xs = orbifoldDegree b xs := by linarith
    simpa [heqa] using ih hm' heqx

/-- All multiplicities in a degree-zero list divide twelve. -/
theorem dvd_twelve_of_orbifoldDegree_eq_zero (hm : ∀ m ∈ ms, 2 ≤ m)
    (hz : orbifoldDegree b ms = 0) : ∀ m ∈ ms, m ∣ 12 := by
  have hl := lower_degree_nonneg b ms hm (by linarith)
  have hu := lower_degree_le b ms hm
  have heq : lowerDegree b ms = orbifoldDegree b ms := by linarith
  intro m hx
  exact dvd_of_weight_eq m (hm m hx) (weights_eq_of_degree_eq b ms hm heq m hx)

private theorem rounded_weight_lower (m : ℕ) (hm : 2 ≤ m) :
    12 * lowerWeight m ≤ (⌊12 * orbWeight m⌋ : ℚ) := by
  have h := (weight_bound m hm).2.2
  have bound (z : ℤ) (hz : (z : ℚ) ≤ 12 * orbWeight m) : z ≤ ⌊12 * orbWeight m⌋ :=
    Int.le_floor.mpr hz
  unfold lowerWeight at *
  split_ifs at * <;> norm_num at *
  · have hx := bound 6 (by norm_num only [Int.cast_ofNat]; linarith)
    exact_mod_cast hx
  · have hx := bound 8 (by norm_num only [Int.cast_ofNat]; linarith)
    exact_mod_cast hx
  · have hx := bound 9 (by norm_num only [Int.cast_ofNat]; linarith)
    exact_mod_cast hx
  · have hx := bound 10 (by norm_num only [Int.cast_ofNat]; linarith)
    exact_mod_cast hx

private theorem rounded_cons (b m n : ℕ) (ms : List ℕ) :
    roundedOrbifoldDegree b (m :: ms) n =
      roundedOrbifoldDegree b ms n + ⌊(n : ℚ) * orbWeight m⌋ := by
  simp [roundedOrbifoldDegree, orbWeight]
  ring

private theorem rounded_lower (b : ℕ) (ms : List ℕ) (hm : ∀ m ∈ ms, 2 ≤ m) :
    12 * lowerDegree b ms ≤ (roundedOrbifoldDegree b ms 12 : ℚ) := by
  induction ms with
  | nil =>
    simp [lowerDegree, roundedOrbifoldDegree]
  | cons a xs ih =>
    rw [lower_cons, rounded_cons, Int.cast_add, mul_add]
    have ha := rounded_weight_lower a (hm a (by simp))
    have hb := ih (fun m hx ↦ hm m (by simp [hx]))
    norm_num at *
    linarith

/-- Rounding at twelve detects strict negativity, with no bound on the
number or size of the multiplicities. -/
theorem roundedOrbifoldDegree_twelve_neg_iff (hm : ∀ m ∈ ms, 2 ≤ m) :
    roundedOrbifoldDegree b ms 12 < 0 ↔ orbifoldDegree b ms < 0 := by
  constructor
  · intro h
    by_contra hn
    have hn' : 0 ≤ orbifoldDegree b ms := le_of_not_gt hn
    have hl := lower_degree_nonneg b ms hm hn'
    have hr := rounded_lower b ms hm
    have hc : (roundedOrbifoldDegree b ms 12 : ℚ) < 0 := by exact_mod_cast h
    linarith
  · intro h
    have hr := roundedOrbifoldDegree_le b ms 12
    norm_num at hr
    have hc : (roundedOrbifoldDegree b ms 12 : ℚ) < 0 := by linarith
    exact_mod_cast hc

end ComplexGeometry
