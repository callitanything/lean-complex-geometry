module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Approximating a positive slope from above with arbitrarily large denominators
-/

@[expose] public noncomputable section

namespace ComplexGeometry.BinaryIntersection

private theorem small_multiple (x : ℝ) :
    ∃ n m : ℤ, 0 < n ∧ |(m : ℝ) - n * x| < 1 / 4 := by
  let y (i : Fin 5) : ℝ := i.val * x
  let t (i : Fin 5) := 4 * Int.fract (y i)
  have ht (i : Fin 5) : 0 ≤ ⌊t i⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg (by norm_num) (Int.fract_nonneg _))
  have hl (i : Fin 5) : ⌊t i⌋ < 4 := by
    rw [Int.floor_lt]
    unfold t
    push_cast
    linarith [Int.fract_lt_one (y i)]
  let bucket (i : Fin 5) : Fin 4 := ⟨⌊t i⌋.toNat, by have := hl i; omega⟩
  obtain ⟨i,j,hij,h⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket (by simp)
  have he : ⌊t i⌋ = ⌊t j⌋ := by
    have he : ⌊t i⌋.toNat = ⌊t j⌋.toNat := congrArg Fin.val h
    have := ht i
    have := ht j
    omega
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm h.symm he.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
  refine ⟨(j.val : ℤ) - i.val,⌊y j⌋ - ⌊y i⌋,by omega,?_⟩
  have ha := Int.floor_le (t i)
  have hb := Int.lt_floor_add_one (t i)
  rw [he] at ha hb
  have hc := Int.floor_le (t j)
  have hd := Int.lt_floor_add_one (t j)
  have hi := Int.floor_add_fract (y i)
  have hj := Int.floor_add_fract (y j)
  unfold t y at ha hb hc hd
  unfold y at hi hj ⊢
  push_cast
  rw [abs_lt]
  constructor <;> linarith only [ha,hb,hc,hd,hi,hj]

private theorem small_nonneg_multiple (x : ℝ) :
    ∃ n m : ℤ, 0 < n ∧ 0 ≤ (m : ℝ) - n * x ∧ (m : ℝ) - n * x < 1 / 4 := by
  obtain ⟨n,m,hn,h⟩ := small_multiple x
  rcases le_or_gt 0 ((m : ℝ) - n * x) with he | he
  · exact ⟨n,m,hn,he,lt_of_le_of_lt (le_abs_self _) h⟩
  let δ := (n : ℝ) * x - m
  have hd : 0 < δ := by unfold δ; linarith
  have hl : δ < 1 / 4 := by unfold δ; linarith [(abs_lt.mp h).1]
  let k := ⌊1 / δ⌋
  have hk : 1 ≤ k := Int.le_floor.mpr (by rw [Int.cast_one,le_div_iff₀ hd]; linarith)
  have hu : (k : ℝ) * δ ≤ 1 := (le_div_iff₀ hd).mp (Int.floor_le _)
  have hv : 1 < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)
  refine ⟨k * n,k * m + 1,mul_pos (by omega) hn,?_⟩
  have heq : ((↑(k * m + 1) : ℝ) - ↑(k * n) * x) = 1 - k * δ := by
    unfold δ
    push_cast
    ring
  rw [heq]
  constructor <;> linarith

/-- The error is measured after multiplying the slope by the denominator.
Equality is allowed for a rational slope. -/
theorem exists_upper_approximation {r : ℝ} (hr : 0 < r) (N : ℝ) :
    ∃ n m : ℤ, 0 < n ∧ 0 < m ∧ N < n ∧
      0 ≤ (m : ℝ) - n * r ∧ (m : ℝ) - n * r < 1 / 4 := by
  obtain ⟨k,hk⟩ := exists_int_gt (max 0 N)
  obtain ⟨hk₀,hkN⟩ := max_lt_iff.mp hk
  obtain ⟨i,m,hi,he,hf⟩ := small_nonneg_multiple (k * r)
  rw [← mul_assoc, ← Int.cast_mul] at he hf
  have h : 1 ≤ (i : ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
  have hn : (k : ℝ) ≤ ↑(i * k) := by rw [Int.cast_mul]; exact le_mul_of_one_le_left hk₀.le h
  have hp := hk₀.trans_le hn
  have hm := (mul_pos hp hr).trans_le (sub_nonneg.mp he)
  exact ⟨i * k,m,by exact_mod_cast hp,by exact_mod_cast hm,hkN.trans_le hn,he,hf⟩

end ComplexGeometry.BinaryIntersection
