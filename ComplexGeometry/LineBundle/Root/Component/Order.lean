module

public import ComplexGeometry.Algebra.Character.CharacterOrder
public import ComplexGeometry.LineBundle.Pullback.Descent
public import ComplexGeometry.LineBundle.Picard.Order
public import ComplexGeometry.LineBundle.Root.Component.Basic
public import ComplexGeometry.LineBundle.Tensor.Local

/-!
# Descent from a component and the order of a torsion line

Each component determines a phase for the descended section. The order
divides the covering degree even when the base is noncompact.
-/

@[expose] public noncomputable section

open Bundle Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle.Root

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [ConnectedSpace M] (a : L.Root s hn hs)

/-- The tautological frame restricted to the specified component. -/
def componentFrame :
    (L.pullback (isLocalDiffeomorph_componentBase a).contMDiff).sections :=
  ⟨fun x ↦ x.val.value, by
    exact ((L.pullback isLocalDiffeomorph_base.contMDiff).pullbackSections
      (isLocalDiffeomorph_subtypeVal (component a)).contMDiff
      (tautological (s := s) (hn := hn) (hs := hs))).property
  ⟩

omit [T2Space M] [ConnectedSpace M] in
@[simp]
theorem componentFrame_apply (x : component a) :
    (componentFrame a).val x = x.val.value := by
  rfl

omit [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [ConnectedSpace M] in
theorem orderOf_componentCharacter :
    orderOf (componentCharacter a) = Nat.card (componentGroup a) := by
  rw [orderOf_character_eq_card_range]
  exact (Nat.card_congr (MonoidHom.ofInjective (componentCharacter_injective a)).toEquiv).symm

theorem existsUnique_descended_frame_iff (d : ℕ) :
    (∃! t : (L.power d).sections, ∀ x : component a,
      t.val (componentBase a x) = x.val.value ^ d) ↔ Nat.card (componentGroup a) ∣ d := by
  constructor
  · rintro ⟨t, ht, _⟩
    rw [← orderOf_componentCharacter a]
    apply orderOf_dvd_of_pow_eq_one
    apply MonoidHom.ext
    intro g
    have h := (ht (g • ⟨a, mem_connectedComponent⟩)).symm.trans
      (ht ⟨a, mem_connectedComponent⟩)
    have hv : ((componentCharacter a g : ℂ) * a.value) ^ d = a.value ^ d := by
      simpa [componentBase_smul, val_component_smul, value_smul, componentCharacter] using h
    rw [mul_pow] at hv
    have hc : (componentCharacter a g : ℂ) ^ d = 1 := by
      apply mul_right_cancel₀ (pow_ne_zero _ a.value_ne_zero)
      simpa using hv
    apply Units.ext
    simpa only [MonoidHom.pow_apply, MonoidHom.one_apply, Units.val_pow_eq_pow_val, Units.val_one] using hc
  · intro hd
    have hc : componentCharacter a ^ d = 1 := by
      rw [← orderOf_componentCharacter a] at hd
      exact orderOf_dvd_iff_pow_eq_one.mp hd
    let u : ((L.power d).pullback (isLocalDiffeomorph_componentBase a).contMDiff).sections :=
      ⟨fun x ↦ x.val.value ^ d, by
        have hh := (L.pullback (isLocalDiffeomorph_componentBase a).contMDiff).pow_mem_power
          (componentFrame a).property d
        exact hh⟩
    have hi : ∀ x y : component a, componentBase a x = componentBase a y → u.val x = u.val y := by
      intro x y hxy
      obtain ⟨g, hg, _⟩ := existsUnique_component_smul a x y hxy
      have he := congrArg (fun f : componentGroup a →* ℂˣ ↦ f g) hc
      have hg' : (componentCharacter a g : ℂ) ^ d = 1 := by
        simpa only [MonoidHom.pow_apply, MonoidHom.one_apply, Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val he
      change x.val.value ^ d = y.val.value ^ d
      rw [← hg, val_component_smul, value_smul, mul_pow]
      change x.val.value ^ d = (componentCharacter a g : ℂ) ^ d * x.val.value ^ d
      rw [hg', one_mul]
    obtain ⟨t, he, hu⟩ := ((L.power d).existsUnique_descent
      (isLocalDiffeomorph_componentBase a) (surjective_componentBase a) u).mpr hi
    refine ⟨t, ?_, ?_⟩
    · intro x
      exact congrFun (congrArg Subtype.val he) x
    · intro v hv
      apply hu v
      apply Subtype.ext
      funext x
      exact hv x

theorem isTrivial_power_card_componentGroup :
    (L.power (Nat.card (componentGroup a))).IsTrivial := by
  obtain ⟨t, ht, _⟩ := (existsUnique_descended_frame_iff a _).mpr (dvd_refl _)
  refine ⟨t, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := surjective_componentBase a y
  rw [ht x]
  exact pow_ne_zero _ x.val.value_ne_zero

theorem orderOf_dvd_card_componentGroup :
    orderOf L.picardClass ∣ Nat.card (componentGroup a) := by
  exact ((L.isTrivial_natPower_iff _).mp (isTrivial_power_card_componentGroup a))

theorem card_componentGroup_of_orderOf (h : n = orderOf L.picardClass) :
    Nat.card (componentGroup a) = n := by
  apply Nat.dvd_antisymm (card_componentGroup_dvd a)
  exact h.symm ▸ orderOf_dvd_card_componentGroup a

theorem componentGroup_eq_top_of_orderOf (h : n = orderOf L.picardClass) :
    componentGroup a = ⊤ := by
  let : NeZero n := ⟨hn.ne'⟩
  apply Subgroup.eq_top_of_card_eq
  exact (card_componentGroup_of_orderOf a h).trans (Complex.card_rootsOfUnity n).symm

end ComplexGeometry.LineCocycle.Root
