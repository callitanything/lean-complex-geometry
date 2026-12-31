module

public import ComplexGeometry.Surface.Bielliptic.Group.Extension
public import ComplexGeometry.Surface.Bielliptic.Classification.ProductQuotient

/-!
# Recognizing the canonical order from the fundamental group

Every abelian subgroup of finite index contains a nontrivial vertical
translation. Commuting with this translation forces the vertical linear
part to be one.
-/

@[expose] public noncomputable section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {n m : ℕ} {d : BiellipticData n m} {E Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
  {π : d.Product → Y}

namespace BiellipticData.IsPresentation

variable (h : d.IsPresentation E π)

/-- The vertical linear part, evaluated by a difference at two points. -/
def multiplier (g : deck (π ∘ d.project)) : ℂ :=
  (g • ((0, 1) : ℂ × ℂ)).2 - (g • (0 : ℂ × ℂ)).2

omit [TopologicalSpace Y] in
theorem multiplier_transform {g : deck (π ∘ d.project)} {k l : ℕ} {w : d.lattice}
    (hg : ∀ x : ℂ × ℂ, g • x = d.transform k l x + w.val) : multiplier g = d.c ^ k := by
  simp [multiplier, hg, transform]

include h in
theorem snd_smul (g : deck (π ∘ d.project)) (x : ℂ × ℂ) :
    (g • x).2 = multiplier g * x.2 + (g • (0 : ℂ × ℂ)).2 := by
  obtain ⟨k, l, w, hg⟩ := h.deck_transform g
  rw [multiplier_transform hg]
  simp [hg, transform, add_assoc]

include h in
theorem multiplier_ne_zero (g : deck (π ∘ d.project)) : multiplier g ≠ 0 := by
  obtain ⟨k, l, w, hg⟩ := h.deck_transform g
  rw [multiplier_transform hg]
  exact pow_ne_zero _ (d.primitive.ne_zero (Nat.zero_lt_of_lt d.nontrivial).ne')

def character : deck (π ∘ d.project) →* ℂˣ where
  toFun g := Units.mk0 (multiplier g) (h.multiplier_ne_zero g)
  map_one' := Units.ext (by simp [multiplier])
  map_mul' g f := Units.ext (by
    change multiplier (g * f) = multiplier g * multiplier f
    rw [multiplier, mul_smul, mul_smul, h.snd_smul g (f • (0, 1)), h.snd_smul g (f • (0 : ℂ × ℂ))]
    unfold multiplier
    ring)

theorem dvd_index_kernel : n ∣ h.character.ker.index := by
  obtain ⟨g, hg⟩ := h.exists_deck_transform 1 0 0
  have hc : (h.character g : ℂ) = d.c := (multiplier_transform hg).trans (pow_one _)
  have hv := h.character.range.orderOf_dvd_natCard (show h.character g ∈ h.character.range
    from ⟨g, rfl⟩)
  rw [← orderOf_units, hc, ← d.primitive.eq_orderOf] at hv
  rwa [Subgroup.index_ker]

theorem character_eq_one_of_commuting {g : deck (π ∘ d.project)}
    {v : d.fiber} (hv : v ≠ 0) (hc : g * h.vertical (.ofAdd v) = h.vertical (.ofAdd v) * g) :
    h.character g = 1 := by
  have hh := congrArg (fun f : deck (π ∘ d.project) ↦ (f • (0 : ℂ × ℂ)).2) hc
  simp only [mul_smul, h.vertical_smul, add_zero, Prod.snd_add] at hh
  rw [h.snd_smul g] at hh
  apply Units.ext
  change multiplier g = 1
  apply mul_right_cancel₀ (show v.val ≠ 0 from fun he ↦ hv (Subtype.ext he))
  rw [one_mul]
  change multiplier g * v.val + _ = v.val + _ at hh
  exact add_right_cancel hh

theorem abelian_le_kernel (H : Subgroup (deck (π ∘ d.project))) [IsMulCommutative H]
    (hi : H.index ≠ 0) : H ≤ h.character.ker := by
  have := ZLattice.module_free ℝ d.fiber
  have := ZLattice.module_finite ℝ d.fiber
  let b := finBasisOfFinrankEq ℤ d.fiber
    (show finrank ℤ d.fiber = 2 by rw [ZLattice.rank ℝ _, Complex.finrank_real_complex])
  obtain ⟨k, hk, _, hw⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi
    (h.vertical (.ofAdd (b 0)))
  rw [← map_pow, ← ofAdd_nsmul] at hw
  have hv : k • b 0 ≠ 0 := by
    intro he
    have ht : k • (b 0).val = 0 := congrArg Subtype.val he
    rw [nsmul_eq_mul] at ht
    exact b.ne_zero 0 (Subtype.ext ((mul_eq_zero.mp ht).resolve_left
      (by exact_mod_cast hk.ne')))
  intro g hg
  apply h.character_eq_one_of_commuting hv
  exact congrArg Subtype.val (isMulCommutative_iff.mp (inferInstance : IsMulCommutative H)
    ⟨g, hg⟩ ⟨_, hw⟩)

include h in
theorem dvd_index (H : Subgroup (deck (π ∘ d.project))) [IsMulCommutative H] :
    n ∣ H.index := by
  by_cases hi : H.index = 0
  · rw [hi]; exact dvd_zero _
  exact h.dvd_index_kernel.trans (Subgroup.index_dvd_of_le (h.abelian_le_kernel H hi))

end BiellipticData.IsPresentation

end ComplexGeometry
