module

public import ComplexGeometry.Algebra.GroupExtension.Central.VirtualNilpotence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The dilation and translation obstruction to virtual nilpotence
-/

public section

open scoped commutatorElement

namespace ComplexGeometry

private theorem dilation_pow {G X : Type*} [Group G] [MulAction G X]
    (p : X → ℝ) (s : G) (a : ℝ) (hs : ∀ x, p (s • x) = a * p x)
    (k : ℕ) (x : X) : p (s ^ k • x) = a ^ k * p x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, hs, ih, pow_succ']
    ring

private theorem translation_pow {G X : Type*} [Group G] [MulAction G X]
    (p : X → ℝ) (t : G) (b : ℝ) (ht : ∀ x, p (t • x) = p x + b)
    (k : ℕ) (x : X) : p (t ^ k • x) = p x + (k : ℝ) * b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, ht, ih, Nat.cast_succ]
    ring

private theorem commutator_translation {G X : Type*} [Group G] [MulAction G X]
    (p : X → ℝ) (u v : G) (α β : ℝ)
    (hu : ∀ x, p (u • x) = p x + β) (hv : ∀ x, p (v • x) = α * p x)
    (z : X) : p ((u * v * u⁻¹ * v⁻¹) • z) = p z + (1 - α) * β := by
  let w := (v * u)⁻¹ • z
  have hw : (v * u) • w = z := by simp [w, mul_smul]
  have hprod : (u * v * u⁻¹ * v⁻¹) * (v * u) = u * v := by group
  have hh : p ((u * v * u⁻¹ * v⁻¹) • z) = p ((u * v) • w) := by
    rw [← hw, ← mul_smul, hprod]
  rw [hh, mul_smul, hu, hv, ← hw, mul_smul, hv, hu]
  ring

/-- Only the two specified elements need to have affine action on the
real coordinate. The action need not be faithful. -/
theorem not_virtuallyNilpotent_of_dilation {G X : Type*} [Group G] [MulAction G X]
    [Nonempty X] (p : X → ℝ) (s t : G) {a b : ℝ} (ha : 1 < a) (hb : b ≠ 0)
    (hs : ∀ x, p (s • x) = a * p x) (ht : ∀ x, p (t • x) = p x + b) :
    ¬ Group.IsVirtuallyNilpotent G := by
  intro hv
  obtain ⟨H, hnil, hfinite⟩ := hv
  let : H.FiniteIndex := hfinite
  obtain ⟨i, hi, _, hsi⟩ := H.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := H)) s
  obtain ⟨j, hj, _, htj⟩ := H.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := H)) t
  let S : H := ⟨s ^ i, hsi⟩
  let T : H := ⟨t ^ j, htj⟩
  let α : ℝ := a ^ i
  have hα : 1 < α := one_lt_pow₀ ha hi.ne'
  have hS (x : X) : p ((S : G) • x) = α * p x := dilation_pow p s a hs i x
  have hT (x : X) : p ((T : G) • x) = p x + (j : ℝ) * b := translation_pow p t b ht j x
  have hβ : (j : ℝ) * b ≠ 0 := mul_ne_zero (by exact_mod_cast hj.ne') hb
  have hrec : ∀ k : ℕ, ∃ u : H, u ∈ (⊤ : Subgroup H).lowerCentralSeries k ∧
      ∃ β : ℝ, β ≠ 0 ∧ ∀ x : X, p ((u : G) • x) = p x + β := by
    intro k
    induction k with
    | zero =>
      exact ⟨T, by simp, (j : ℝ) * b, hβ, hT⟩
    | succ k ih =>
      obtain ⟨u, hu, β, hβ', hu'⟩ := ih
      refine ⟨⁅u, S⁆, ?_, (1 - α) * β, mul_ne_zero (sub_ne_zero.mpr (ne_of_gt hα).symm) hβ', ?_⟩
      · rw [Subgroup.lowerCentralSeries_succ]
        exact Subgroup.commutator_mem_commutator hu (Subgroup.mem_top S)
      · intro x
        change p (((u : G) * (S : G) * (u : G)⁻¹ * (S : G)⁻¹) • x) = _
        exact commutator_translation p (u : G) (S : G) α β hu' hS x
  obtain ⟨k, hk⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hnil
  obtain ⟨u, hu, β, hβ', hu'⟩ := hrec k
  rw [hk, Subgroup.mem_bot] at hu
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hh := hu' x
  rw [hu] at hh
  simp at hh
  exact hβ' (by linarith)

end ComplexGeometry
