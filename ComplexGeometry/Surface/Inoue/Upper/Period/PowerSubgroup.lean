module

public import ComplexGeometry.Surface.Inoue.Upper.Family.Extension
public import Mathlib.Data.ZMod.Basic

/-!
# Subgroups defined by divisibility of the height exponent
-/

@[expose] public noncomputable section

open Function

namespace ComplexGeometry.UpperExtension

variable (d : UpperExtension) (n : ℕ)

def residue : d.group →* Multiplicative (ZMod n) :=
  (Int.castAddHom (ZMod n)).toMultiplicative.comp d.exponent

theorem residue_surjective : Surjective (d.residue n) := by
  intro y
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective y.toAdd
  obtain ⟨g, hg⟩ := d.exponent_surjective (.ofAdd m)
  refine ⟨g, ?_⟩
  change Multiplicative.ofAdd ((d.exponent g).toAdd : ZMod n) = y
  rw [hg]
  exact congrArg Multiplicative.ofAdd hm

theorem mem_residue_ker (g : d.group) :
    g ∈ (d.residue n).ker ↔ (n : ℤ) ∣ (d.exponent g).toAdd := by
  rw [MonoidHom.mem_ker, ← Multiplicative.toAdd.injective.eq_iff]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _

theorem exponent_normal_form (g : d.group) :
    ∃ l ∈ d.level, g.val = l * d.step ^ (d.exponent g).toAdd := by
  obtain ⟨l, hl, m, he⟩ := d.normal_form _ g.property
  have hn : (d.exponent g).toAdd = m := by
    apply (zpow_right_strictMono₀ d.expands).injective
    have h := d.pow_exponent g
    rw [he, UpperAffine.mul_a, (d.diagonal_eq hl).1, one_mul, zpow_a] at h
    exact h
  exact ⟨l, hl, by rw [hn, he]⟩

theorem power_group (e : UpperExtension) (hl : e.level = d.level)
    (ht : e.step = d.step ^ n) :
    e.group = (d.residue n).ker.map d.group.subtype := by
  apply le_antisymm
  · intro g hg
    obtain ⟨l, h, m, rfl⟩ := e.normal_form g hg
    rw [ht, ← zpow_natCast, ← zpow_mul]
    rw [hl] at h
    let u : d.group := ⟨_, d.group.mul_mem (d.le_group h)
      (d.group.zpow_mem d.step_mem ((n : ℤ) * m))⟩
    refine ⟨u, (d.mem_residue_ker _ u).mpr ⟨m, ?_⟩, rfl⟩
    apply (zpow_right_strictMono₀ d.expands).injective
    exact (d.pow_exponent u).trans (by
      dsimp only [u]
      rw [UpperAffine.mul_a, (d.diagonal_eq h).1, one_mul, zpow_a])
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨l, h, he⟩ := d.exponent_normal_form g
  obtain ⟨m, hm⟩ := (d.mem_residue_ker _ g).mp hg
  change g.val ∈ e.group
  rw [he, hm, zpow_mul, zpow_natCast, ← ht]
  rw [← hl] at h
  exact e.group.mul_mem (e.le_group h) (e.group.zpow_mem e.step_mem m)

end ComplexGeometry.UpperExtension
