module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Signs of a real character on a virtually cyclic group
-/

public section

namespace ComplexGeometry

variable {G : Type*} [Group G] {g : G}

/-- Elements on the same side of zero have a common positive power. -/
theorem exists_pow_eq_pow_of_character_neg (hi : (Subgroup.zpowers g).FiniteIndex)
    (χ : G →* Multiplicative ℝ) (hg : (χ g).toAdd < 0) {x : G} (hx : (χ x).toAdd < 0) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ g ^ m = x ^ n := by
  obtain ⟨n, hn, _, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.finiteIndex_iff.mp hi) x
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hm
  have he := congrArg χ hk
  rw [map_zpow, map_pow] at he
  have hh := congrArg Multiplicative.toAdd he
  change k • (χ g).toAdd = n • (χ x).toAdd at hh
  rw [zsmul_eq_mul, nsmul_eq_mul] at hh
  have hkpos : (0 : ℝ) < k := by
    by_contra! h
    exact (mul_neg_of_pos_of_neg (by exact_mod_cast hn : (0 : ℝ) < n) hx).not_ge
      (hh ▸ mul_nonneg_of_nonpos_of_nonpos h hg.le)
  have : (0 : ℤ) < k := by exact_mod_cast hkpos
  refine ⟨k.toNat, n, by omega, hn, ?_⟩
  rwa [← zpow_natCast, Int.toNat_of_nonneg this.le]

theorem character_eq_one_iff_of_finiteIndex_zpowers (hi : (Subgroup.zpowers g).FiniteIndex)
    (χ : G →* Multiplicative ℝ) (hg : χ g ≠ 1) (x : G) :
    χ x = 1 ↔ IsOfFinOrder x := by
  have hn (a : G) (ha : χ a ≠ 1) : (χ a).toAdd ≠ 0 :=
    fun h ↦ ha (Multiplicative.toAdd.injective h)
  constructor
  · intro hx
    obtain ⟨n, hpos, _, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (Subgroup.finiteIndex_iff.mp hi) x
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hm
    have he := congrArg χ hk
    rw [map_zpow, map_pow, hx, one_pow] at he
    have hh := congrArg Multiplicative.toAdd he
    change k • (χ g).toAdd = 0 at hh
    rw [zsmul_eq_mul] at hh
    have hk0 : k = 0 := by exact_mod_cast (mul_eq_zero.mp hh).resolve_right (hn g hg)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hpos, by simpa [hk0] using hk.symm⟩
  · intro hx
    obtain ⟨n, hn₀, he⟩ := hx.exists_pow_eq_one
    by_contra h
    have he' := congrArg χ he
    rw [map_pow, map_one] at he'
    have hh := congrArg Multiplicative.toAdd he'
    change n • (χ x).toAdd = 0 at hh
    rw [nsmul_eq_mul] at hh
    exact mul_ne_zero (by exact_mod_cast hn₀.ne') (hn x h) hh

end ComplexGeometry
