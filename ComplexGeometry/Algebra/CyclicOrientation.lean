module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Orienting an infinite cyclic group by a real character
-/

public section

open Subgroup

namespace ComplexGeometry

variable {G : Type*} [Group G]

private theorem eq_of_neg_generators (χ : G →* Multiplicative ℝ) {g x : G}
    (hg : zpowers g = ⊤) (hn : (χ g).toAdd < 0)
    (hx : zpowers x = ⊤) (hm : (χ x).toAdd < 0) : x = g := by
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (show x ∈ zpowers g by rw [hg]; exact mem_top x)
  obtain ⟨l, hl⟩ := mem_zpowers_iff.mp (show g ∈ zpowers x by rw [hx]; exact mem_top g)
  have he := congrArg χ hk
  rw [map_zpow] at he
  have hh := congrArg Multiplicative.toAdd he
  change k • (χ g).toAdd = (χ x).toAdd at hh
  rw [zsmul_eq_mul] at hh
  have hkpos : (0 : ℝ) < k := by
    by_contra! h
    exact hm.not_ge (hh ▸ mul_nonneg_of_nonpos_of_nonpos h hn.le)
  have heq : g ^ (l * k) = g := by rw [mul_comm, zpow_mul, hk, hl]
  have he' := congrArg χ heq
  rw [map_zpow] at he'
  have hh' := congrArg Multiplicative.toAdd he'
  change (l * k) • (χ g).toAdd = (χ g).toAdd at hh'
  rw [zsmul_eq_mul] at hh'
  have h1 : ((l * k : ℤ) : ℝ) = 1 := mul_right_cancel₀ hn.ne (hh'.trans (one_mul _).symm)
  have hk1 := Int.eq_one_of_mul_eq_one_left (by exact_mod_cast hkpos.le : 0 ≤ k)
    (by exact_mod_cast h1 : l * k = 1)
  simpa [hk1] using hk.symm

theorem existsUnique_neg_generator [IsCyclic G] (χ : G →* Multiplicative ℝ)
    (hne : ∃ g, χ g ≠ 1) :
    ∃! g, zpowers g = ⊤ ∧ (χ g).toAdd < 0 := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic G)
  have h' : (χ g).toAdd ≠ 0 := by
    intro h
    have he : χ g = 1 := Multiplicative.toAdd.injective h
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp (show a ∈ zpowers g by rw [hg]; exact mem_top a)
    exact ha (by rw [map_zpow, he, one_zpow])
  have hex : ∃ x, zpowers x = ⊤ ∧ (χ x).toAdd < 0 := by
    rcases lt_or_gt_of_ne h' with h | h
    · exact ⟨g, hg, h⟩
    · refine ⟨g⁻¹, zpowers_inv.trans hg, ?_⟩
      rw [map_inv]
      exact neg_neg_of_pos h
  obtain ⟨x, hx, hn⟩ := hex
  exact ⟨x, ⟨hx, hn⟩, fun y hy ↦ eq_of_neg_generators χ hx hn hy.1 hy.2⟩

end ComplexGeometry
