module

public import ComplexGeometry.Algebra.IntersectionMatrix.ArmLengths
public import ComplexGeometry.Surface.Elliptic.KodairaDimension.OrbifoldZero
public import ComplexGeometry.Algebra.IntersectionMatrix.ArmCover
public import Mathlib.Algebra.GCDMonoid.Finset

/-! # The three possible lengths of a balanced three-arm graph -/

@[expose] public noncomputable section

open Function SimpleGraph
open scoped Classical
namespace ComplexGeometry.IntersectionMatrix

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℕ)
  (hbal : ∀ v, 2 * w v = ∑ u, if G.Adj v u then w u else 0)

include hbal in
/-- The three arm lengths give one of the three Euclidean reciprocal triples. -/
theorem three_arm_length_cases {root : V} (hpos : ∀ v, 0 < w v)
    (A B C : DescendingArm G w root) (hdeg : G.degree root = 3)
    (hab : A.start ≠ B.start) (hac : A.start ≠ C.start) (hbc : B.start ≠ C.start) :
    [A.path.length + 2, B.path.length + 2, C.path.length + 2].Perm [2,3,6] ∨
    [A.path.length + 2, B.path.length + 2, C.path.length + 2].Perm [2,4,4] ∨
    [A.path.length + 2, B.path.length + 2, C.path.length + 2] = [3,3,3] := by
  classical
  have hw : (w root : ℚ) ≠ 0 := by exact_mod_cast (hpos root).ne'
  have hinv (T : DescendingArm G w root) :
      (1 : ℚ) / ((T.path.length + 2 : ℕ) : ℚ) = (w T.finish : ℚ) / (w root : ℚ) := by
    have hk : ((T.path.length + 2 : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (show T.path.length + 2 ≠ 0 by omega)
    apply (div_eq_div_iff hk hw).2
    have hr := (DescendingArm.root_start_weight_eq_length_mul G w hbal T hpos).1
    have hrq : (w root : ℚ) = ((T.path.length + 2 : ℕ) : ℚ) * (w T.finish : ℚ) := by
      exact_mod_cast hr
    simpa [mul_comm] using hrq
  have hsum := three_arm_leaf_weights_sum G w hbal hpos A B C hdeg hab hac hbc
  have hsumq : (w root : ℚ) = (w A.finish : ℚ) + (w B.finish : ℚ) + (w C.finish : ℚ) := by
    exact_mod_cast hsum
  have hrec : (1 : ℚ) / ((A.path.length + 2 : ℕ) : ℚ) +
      1 / ((B.path.length + 2 : ℕ) : ℚ) +
      1 / ((C.path.length + 2 : ℕ) : ℚ) = 1 := by
    rw [hinv A, hinv B, hinv C, ← add_div, ← add_div, ← hsumq, div_self hw]
  have hm : ∀ m ∈ [A.path.length + 2, B.path.length + 2, C.path.length + 2], 2 ≤ m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro m hm
    rcases hm with rfl | rfl | rfl <;> omega
  have hz : orbifoldDegree 0 [A.path.length + 2, B.path.length + 2, C.path.length + 2] = 0 := by
    simp only [orbifoldDegree, Nat.cast_zero, zero_sub, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Nat.cast_add, Nat.cast_ofNat]
    push_cast at hrec
    linarith
  have hcases := (orbifoldDegree_eq_zero_iff (b := 0)
    (ms := [A.path.length + 2, B.path.length + 2, C.path.length + 2]) hm).mp hz
  simpa using hcases

include hbal in
/-- The primitive root weight is the largest denominator of the arm-length triple. -/
theorem three_arm_primitive_root_cases {root : V} (hpos : ∀ v, 0 < w v)
    (A B C : DescendingArm G w root) (hdeg : G.degree root = 3)
    (hab : A.start ≠ B.start) (hac : A.start ≠ C.start) (hbc : B.start ≠ C.start)
    (hcover : ∀ t, t = root ∨ t ∈ A.path.support ∨ t ∈ B.path.support ∨ t ∈ C.path.support)
    (hprimitive : Finset.univ.gcd w = 1) :
    ([A.path.length + 2, B.path.length + 2, C.path.length + 2].Perm [2,3,6] ∧ w root = 6) ∨
    ([A.path.length + 2, B.path.length + 2, C.path.length + 2].Perm [2,4,4] ∧ w root = 4) ∨
    ([A.path.length + 2, B.path.length + 2, C.path.length + 2] = [3,3,3] ∧ w root = 3) := by
  let ks := [A.path.length + 2, B.path.length + 2, C.path.length + 2]
  have hresult (K : ℕ) (hmem : K ∈ ks) (hdiv : ∀ k ∈ ks, k ∣ K) : w root = K := by
    apply three_arm_root_of_max_denominator G w hbal hpos A B C K hmem
    · exact hdiv _ (by simp [ks])
    · exact hdiv _ (by simp [ks])
    · exact hdiv _ (by simp [ks])
    · exact hcover
    · exact hprimitive
  have hcases := three_arm_length_cases G w hbal hpos A B C hdeg hab hac hbc
  change ks.Perm [2,3,6] ∨ ks.Perm [2,4,4] ∨ ks = [3,3,3] at hcases
  rcases hcases with h | h | h
  · refine .inl ⟨h, ?_⟩
    apply hresult 6
    · exact h.mem_iff.mpr (by simp)
    · intro k hk
      have hk' := h.mem_iff.mp hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
      rcases hk' with rfl | rfl | rfl <;> decide
  · refine .inr (.inl ⟨h, ?_⟩)
    apply hresult 4
    · exact h.mem_iff.mpr (by simp)
    · intro k hk
      have hk' := h.mem_iff.mp hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
      rcases hk' with rfl | rfl | rfl <;> decide
  · refine .inr (.inr ⟨h, ?_⟩)
    apply hresult 3
    · rw [h]; simp
    · intro k hk
      rw [h] at hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> decide

include hbal in
/-- A primitive three-arm graph has one of the three numerical patterns. -/
theorem three_arm_primitive_numerical_cases {root : V} (hpos : ∀ v, 0 < w v)
    (A B C : DescendingArm G w root) (hdeg : G.degree root = 3)
    (hab : A.start ≠ B.start) (hac : A.start ≠ C.start) (hbc : B.start ≠ C.start)
    (hAB : A.path.support.Disjoint B.path.support)
    (hAC : A.path.support.Disjoint C.path.support)
    (hBC : B.path.support.Disjoint C.path.support)
    (hcover : ∀ t, t = root ∨ t ∈ A.path.support ∨ t ∈ B.path.support ∨ t ∈ C.path.support)
    (hprimitive : Finset.univ.gcd w = 1) :
    (Fintype.card V = 9 ∧ w root = 6) ∨
    (Fintype.card V = 8 ∧ w root = 4) ∨
    (Fintype.card V = 7 ∧ w root = 3) := by
  have hcard := three_arm_card G w A B C hAB hAC hBC hcover
  rcases three_arm_primitive_root_cases G w hbal hpos A B C hdeg hab hac hbc hcover hprimitive with
    ⟨hp,hw⟩ | ⟨hp,hw⟩ | ⟨hp,hw⟩
  · have hs := hp.sum_eq
    simp only [List.sum_cons, List.sum_nil, add_zero] at hs
    exact .inl ⟨by omega,hw⟩
  · have hs := hp.sum_eq
    simp only [List.sum_cons, List.sum_nil, add_zero] at hs
    exact .inr (.inl ⟨by omega,hw⟩)
  · have hs := congrArg List.sum hp
    simp only [List.sum_cons, List.sum_nil, add_zero] at hs
    exact .inr (.inr ⟨by omega,hw⟩)

end ComplexGeometry.IntersectionMatrix
