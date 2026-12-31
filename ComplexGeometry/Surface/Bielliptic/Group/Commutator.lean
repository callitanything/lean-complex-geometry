module

public import ComplexGeometry.Surface.Bielliptic.Group.Extension
public import ComplexGeometry.Algebra.Lattice.Rotation.DerivedPeriods

/-!
# Commutators on the universal cover of a bi-elliptic surface

The pure fiber periods and the extra translation in the product
presentation both contribute to the commutator group.
-/

public section

open scoped commutatorElement

namespace ComplexGeometry.BiellipticData.IsPresentation

variable {n m : ℕ} {d : BiellipticData n m} {E Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
  {π : d.Product → Y} (h : d.IsPresentation E π)

theorem commutator_eq {k l r s : ℕ} {w t : d.lattice}
    {g f : deck (π ∘ d.project)}
    (hg : ∀ x : ℂ × ℂ, g • x = d.transform k l x + w.val)
    (hf : ∀ x : ℂ × ℂ, f • x = d.transform r s x + t.val)
    (u : d.fiber) (hu : u.val = (d.c ^ k - 1) * (s • d.v + t.val.2) -
      (d.c ^ r - 1) * (l • d.v + w.val.2)) :
    ⁅g, f⁆ = h.vertical (.ofAdd u) := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply h.universal.isCancelSMul.right_cancel' _ _ (0 : ℂ × ℂ)
  rw [mul_smul, mul_smul, mul_smul, h.vertical_smul, hg, hf, hf, hg]
  apply Prod.ext
  · simp only [transform, Prod.fst_add, Prod.fst_zero]
    abel
  · simp only [transform, Prod.snd_add, Prod.snd_zero,
      show (Multiplicative.ofAdd u).toAdd = u from rfl, hu]
    ring

theorem commutator_le :
    commutator (deck (π ∘ d.project)) ≤ d.derivedPeriods.toSubgroup.map h.vertical := by
  apply Subgroup.commutator_le.mpr
  intro g _ f _
  obtain ⟨k, l, w, hg⟩ := h.deck_transform g
  obtain ⟨r, s, t, hf⟩ := h.deck_transform f
  obtain ⟨a, ha, he⟩ := d.exists_difference_pow k s ⟨t.val.2, t.property.2⟩
  obtain ⟨b, hb, hi⟩ := d.exists_difference_pow r l ⟨w.val.2, w.property.2⟩
  refine ⟨.ofAdd (a - b), d.derivedPeriods.sub_mem ha hb, (h.commutator_eq hg hf _ ?_).symm⟩
  rw [Submodule.coe_sub, he, hi]

theorem difference_mem_commutator (x : d.fiber) :
    h.vertical (.ofAdd (d.difference x)) ∈ commutator (deck (π ∘ d.project)) := by
  obtain ⟨g, hg⟩ := h.exists_deck_transform 1 0 0
  obtain ⟨f, hf⟩ := h.exists_deck_transform 0 0 ⟨(0, x.val), d.base.zero_mem, x.property⟩
  rw [← h.commutator_eq hg hf _ (by simp [d.difference_val])]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem extra_mem_commutator :
    h.vertical (.ofAdd d.extra) ∈ commutator (deck (π ∘ d.project)) := by
  obtain ⟨g, hg⟩ := h.exists_deck_transform 1 0 0
  obtain ⟨f, hf⟩ := h.exists_deck_transform 0 1 0
  rw [← h.commutator_eq hg hf _ (by simp [d.extra_val])]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem vertical_mem_commutator_iff (u : d.fiber) :
    h.vertical (.ofAdd u) ∈ commutator (deck (π ∘ d.project)) ↔ u ∈ d.derivedPeriods := by
  constructor
  · intro hu
    obtain ⟨a, ha, he⟩ := h.commutator_le hu
    have he' := h.vertical_injective he
    subst a
    exact ha
  · intro hu
    obtain ⟨_, ⟨x, rfl⟩, _, hz, rfl⟩ := AddSubgroup.mem_sup.mp hu
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    rw [ofAdd_add, ofAdd_zsmul, map_mul, map_zpow]
    exact Subgroup.mul_mem _ (h.difference_mem_commutator x)
      (Subgroup.zpow_mem _ h.extra_mem_commutator _)

end ComplexGeometry.BiellipticData.IsPresentation
