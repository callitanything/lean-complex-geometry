module

public import ComplexGeometry.Surface.Inoue.Upper.Family.Expansion

/-!
# Extending the group of a height level by an expanding generator
-/

@[expose] public noncomputable section

open Function Set
open scoped Pointwise

namespace ComplexGeometry

open UpperAffine

/-- The group acting on the three-dimensional slices and the generator
which moves them. -/
structure UpperExtension where
  level : Subgroup UpperAffine
  step : UpperAffine
  unit : level ≤ diagonal.ker
  period : ∃ g ∈ level, g.b ≠ 0
  expands : 1 < step.a
  centered : step.b = 0
  normalizes : step ∈ Subgroup.normalizer (level : Set UpperAffine)
  weight : ∃ k : ℕ, 0 < k ∧ step ∈ volumeGroup k

namespace UpperExtension

variable (d : UpperExtension)

def group : Subgroup UpperAffine := d.level ⊔ Subgroup.zpowers d.step

theorem le_group : d.level ≤ d.group := le_sup_left

theorem step_mem : d.step ∈ d.group := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)

theorem normal_form (g : UpperAffine) (hg : g ∈ d.group) :
    ∃ l ∈ d.level, ∃ n : ℤ, g = l * d.step ^ n := by
  have h : g ∈ (d.level : Set UpperAffine) * (Subgroup.zpowers d.step : Set UpperAffine) := by
    rw [← Subgroup.coe_mul_of_right_le_normalizer_left _ _
      (Subgroup.zpowers_le.mpr d.normalizes)]
    exact hg
  obtain ⟨l, hl, t, ht, rfl⟩ := h
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp ht
  exact ⟨l, hl, n, rfl⟩

theorem diagonal_eq {l : UpperAffine} (hl : l ∈ d.level) : l.a = 1 ∧ l.r = 1 :=
  (mem_diagonal_ker _).mp (d.unit hl)

theorem expanding : Expanding d.group := by
  obtain ⟨l, hl, hb⟩ := d.period
  obtain ⟨k, hk, hw⟩ := d.weight
  obtain ⟨ha, hr⟩ := d.diagonal_eq hl
  refine ⟨⟨k, hk, sup_le ?_ (Subgroup.zpowers_le.mpr hw)⟩,
    ⟨_, d.step_mem, d.expands, d.centered⟩, ⟨_, d.le_group hl, ha, hb, hr⟩⟩
  intro g hg
  obtain ⟨ha', hr'⟩ := d.diagonal_eq hg
  change ‖det g‖ ^ 2 = g.a ^ k
  simp [det, ha', hr']

theorem zpow_a (g : UpperAffine) (n : ℤ) : (g ^ n).a = g.a ^ n := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp [zpow_negSucc]

theorem exists_exponent (g : d.group) : ∃ n : ℤ, d.step.a ^ n = g.val.a := by
  obtain ⟨l, hl, n, he⟩ := d.normal_form g.val g.property
  refine ⟨n, ?_⟩
  rw [he, mul_a, zpow_a, (d.diagonal_eq hl).1, one_mul]

def exponent : d.group →* Multiplicative ℤ where
  toFun g := .ofAdd (d.exists_exponent g).choose
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply (zpow_right_strictMono₀ d.expands).injective
    exact (d.exists_exponent 1).choose_spec.trans (zpow_zero _).symm
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    apply (zpow_right_strictMono₀ d.expands).injective
    change d.step.a ^ (d.exists_exponent (g * h)).choose =
      d.step.a ^ ((d.exists_exponent g).choose + (d.exists_exponent h).choose)
    rw [zpow_add₀ d.step.pos.ne', (d.exists_exponent (g * h)).choose_spec,
      (d.exists_exponent g).choose_spec, (d.exists_exponent h).choose_spec]
    rfl

theorem pow_exponent (g : d.group) : d.step.a ^ (d.exponent g).toAdd = g.val.a :=
  (d.exists_exponent g).choose_spec

theorem exponent_surjective : Surjective d.exponent := by
  intro n
  refine ⟨⟨d.step ^ n.toAdd, d.group.zpow_mem d.step_mem n.toAdd⟩, ?_⟩
  apply Multiplicative.toAdd.injective
  apply (zpow_right_strictMono₀ d.expands).injective
  exact (d.pow_exponent _).trans (zpow_a _ _)

theorem mem_level_iff (g : d.group) : g.val ∈ d.level ↔ g.val.a = 1 := by
  refine ⟨fun h ↦ (d.diagonal_eq h).1, fun h ↦ ?_⟩
  obtain ⟨l, hl, n, he⟩ := d.normal_form g.val g.property
  rw [he, mul_a, (d.diagonal_eq hl).1, one_mul, zpow_a] at h
  have hn := (zpow_eq_one_iff_right₀ d.step.pos.le d.expands.ne').mp h
  rwa [he, hn, zpow_zero, mul_one]

def inclusion : d.level →* d.group := Subgroup.inclusion d.le_group

theorem ker_exponent : d.exponent.ker = d.inclusion.range := by
  ext g
  rw [MonoidHom.mem_ker, ← Multiplicative.toAdd.injective.eq_iff,
    ← (zpow_right_strictMono₀ d.expands).injective.eq_iff, d.pow_exponent,
    show (1 : Multiplicative ℤ).toAdd = 0 from rfl, zpow_zero, ← d.mem_level_iff]
  constructor
  · exact fun hg ↦ ⟨⟨_, hg⟩, rfl⟩
  rintro ⟨l, rfl⟩
  exact l.property

end UpperExtension

end ComplexGeometry
