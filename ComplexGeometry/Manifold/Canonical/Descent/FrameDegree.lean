module

import ComplexGeometry.Manifold.Canonical.Cover.ComponentVolume
import ComplexGeometry.Manifold.Canonical.Cover.Components
public import ComplexGeometry.Manifold.Canonical.Cover.RootComponent
import ComplexGeometry.Algebra.Character.CharacterOrder
import ComplexGeometry.Manifold.Canonical.Cover.CyclicCover
import ComplexGeometry.Manifold.Canonical.Section.PowerModule
import ComplexGeometry.Manifold.Quotient.DeckDescent

/-!
# Which powers of the tautological frame descend?

For `n = d * k` the chosen frame in degree `n` is a `k`th power precisely
when the degree of a connected component divides `d`. On a noncompact
base the frame itself can affect the answer.
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry.CanonicalRoot

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
  {s : canonicalPower E M n} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (a : CanonicalRoot s hn hs)

variable {d k : ℕ}

theorem orderOf_componentCharacter :
    orderOf (componentCharacter a) = Nat.card (componentGroup a) := by
  rw [orderOf_character_eq_card_range]
  exact (Nat.card_congr (MonoidHom.ofInjective (componentCharacter_injective a)).toEquiv).symm

/-- A ratio with values among finitely many roots of unity is constant on a component. -/
theorem exists_component_phase (hnk : n = d * k)
    (t : canonicalPower E M d) (ht : ∀ y, t.val y ≠ 0) (he : ∀ y, t.val y ^ k = s.val y) :
    ∃ ζ : rootsOfUnity k ℂ, ∀ x : component a,
      x.val.value ^ d = (ζ.val : ℂ) * t.val (componentBase a x) := by
  have hk : 0 < k := by
    by_contra h
    have : k = 0 := Nat.eq_zero_of_not_pos h
    simp [hnk, this] at hn
  let : NeZero k := ⟨hk.ne'⟩
  let q : component a → ℂ := (componentVolume a).val ^ d *
    (powerPullback E (componentBase a) d t.val)⁻¹
  have hq : q ∈ canonicalPower E (component a) 0 := by
    have h := mul_mem_canonicalPower (pow_mem_canonicalPower (componentVolume a).property d)
      (inv_mem_canonicalPower (powerPullback_mem (isLocalDiffeomorph_componentBase a) t.property)
        (fun x ↦ by simpa [powerPullback_componentBase] using ht (componentBase a x)))
    simpa [q] using h
  have hcont : Continuous q := (mem_canonicalPower_zero_iff.mp hq).continuous
  let Z : Set ℂ := Set.range (fun ζ : rootsOfUnity k ℂ ↦ (ζ.val : ℂ))
  have hz : Z.Finite := Set.finite_range _
  have hsub : Set.range q ⊆ Z := by
    rintro z ⟨x, rfl⟩
    obtain ⟨ζ, hζ, _⟩ := unique_phase hnk t ht he x.val
    refine ⟨ζ, ?_⟩
    change (ζ.val : ℂ) = ((componentVolume a).val x ^ d) *
      (powerPullback E (componentBase a) d t.val x)⁻¹
    rw [powerPullback_componentBase]
    change (ζ.val : ℂ) = x.val.value ^ d / t.val (componentBase a x)
    rw [hζ]
    change (ζ.val : ℂ) = (ζ.val : ℂ) * t.val (componentBase a x) / t.val (componentBase a x)
    rw [mul_div_cancel_right₀ _ (ht _)]
  have hconst := (isPreconnected_range hcont).isDiscrete_iff_subsingleton.mp (hz.subset hsub).isDiscrete
  let x₀ : component a := ⟨a, mem_connectedComponent⟩
  obtain ⟨ζ, hζ, _⟩ := unique_phase hnk t ht he a
  refine ⟨ζ, fun x ↦ ?_⟩
  have h := hconst ⟨x, rfl⟩ ⟨x₀, rfl⟩
  change (componentVolume a).val x ^ d * (powerPullback E (componentBase a) d t.val x)⁻¹ =
    (componentVolume a).val x₀ ^ d * (powerPullback E (componentBase a) d t.val x₀)⁻¹ at h
  rw [powerPullback_componentBase] at h
  change x.val.value ^ d / t.val (componentBase a x) =
    a.value ^ d / t.val a.base at h
  rw [hζ, mul_div_cancel_right₀ _ (ht _)] at h
  exact (div_eq_iff (ht _)).mp h

theorem card_componentGroup_dvd_of_frame_power (hnk : n = d * k)
    (t : canonicalPower E M d) (ht : ∀ y, t.val y ≠ 0) (he : ∀ y, t.val y ^ k = s.val y) :
    Nat.card (componentGroup a) ∣ d := by
  obtain ⟨ζ, hζ⟩ := exists_component_phase a hnk t ht he
  rw [← orderOf_componentCharacter a]
  apply orderOf_dvd_of_pow_eq_one
  apply MonoidHom.ext
  intro g
  have h := (hζ (g • ⟨a, mem_connectedComponent⟩)).trans
    ((hζ ⟨a, mem_connectedComponent⟩).symm)
  have hv : ((componentCharacter a g : ℂ) * a.value) ^ d = a.value ^ d := by
    simpa [componentBase_smul, val_component_smul, value_smul, componentCharacter] using h
  rw [mul_pow] at hv
  have hc : (componentCharacter a g : ℂ) ^ d = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero _ a.value_ne_zero)
    simpa using hv
  apply Units.ext
  simpa only [MonoidHom.pow_apply, MonoidHom.one_apply, Units.val_pow_eq_pow_val, Units.val_one] using hc

variable [T2Space M] [ConnectedSpace M]

/-- The component fixes the phase of the descended frame. -/
theorem existsUnique_descended_frame (hd : Nat.card (componentGroup a) ∣ d) :
    ∃! t : canonicalPower E M d, ∀ x : component a, t.val (componentBase a x) = x.val.value ^ d := by
  have hc : componentCharacter a ^ d = 1 := by
    obtain ⟨l, hl⟩ := hd
    apply MonoidHom.ext
    intro g
    have hg : g ^ Nat.card (componentGroup a) = 1 := pow_card_eq_one'
    simp only [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow, hl, pow_mul, hg, one_pow, map_one]
  have hw : (componentVolume a).val ^ d ∈ canonicalPower E (component a) d := by
    simpa using pow_mem_canonicalPower (componentVolume a).property d
  have hinv : ∀ g : componentGroup a,
      powerPullback E (fun x : component a ↦ g • x) d ((componentVolume a).val ^ d) =
        (componentVolume a).val ^ d := by
    intro g
    funext x
    have h := congr_fun (powerPullback_componentVolume_smul a g) x
    have hg := congrArg (fun f : componentGroup a →* ℂˣ ↦ f g) hc
    simp only [MonoidHom.pow_apply, MonoidHom.one_apply] at hg
    have hg' : (componentCharacter a g : ℂ) ^ d = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hg
    simp only [powerPullback, Pi.pow_apply, Pi.smul_apply, smul_eq_mul, zpow_one] at h ⊢
    rw [zpow_natCast, ← mul_pow, h, mul_pow, hg', one_mul]
  obtain ⟨v, ⟨hv, hv'⟩, hu⟩ := (exists_power_descent_iff_invariant
    (isLocalDiffeomorph_componentBase a) (surjective_componentBase a)
    (fun (g : componentGroup a) (x : component a) ↦ g • x)
    (fun g ↦ (isLocalDiffeomorph_component_smul a g).contMDiff)
    (fun g ↦ funext (componentBase_smul a g))
    (fun x y h ↦ (existsUnique_component_smul a x y h).exists) hw).2 hinv
  refine ⟨⟨v, hv⟩, ?_, ?_⟩
  · intro x
    have h := congr_fun hv' x
    simpa [powerPullback_componentBase] using h
  · intro t ht
    apply Subtype.ext
    apply hu t.val
    refine ⟨t.property, ?_⟩
    rw [powerPullback_componentBase]
    funext x
    simpa using ht x

theorem card_componentGroup_dvd_iff_frame_power (hnk : n = d * k) :
    Nat.card (componentGroup a) ∣ d ↔
      ∃ t : canonicalPower E M d, (∀ y, t.val y ≠ 0) ∧ ∀ y, t.val y ^ k = s.val y := by
  constructor
  · intro hd
    obtain ⟨t, ht, _⟩ := existsUnique_descended_frame a hd
    refine ⟨t, ?_, ?_⟩
    · intro y
      obtain ⟨x, rfl⟩ := surjective_componentBase a y
      rw [ht x]
      exact pow_ne_zero _ x.val.value_ne_zero
    · intro y
      obtain ⟨x, rfl⟩ := surjective_componentBase a y
      rw [ht x, ← pow_mul, ← hnk]
      exact x.val.equation
  · rintro ⟨t, ht, he⟩
    exact card_componentGroup_dvd_of_frame_power a hnk t ht he

/-- For each fixed frame all components have the same degree. -/
theorem card_componentGroup_eq (b : CanonicalRoot s hn hs) :
    Nat.card (componentGroup a) = Nat.card (componentGroup b) := by
  open scoped Pointwise in
  obtain ⟨x, hx⟩ := surjective_componentBase b a.base
  obtain ⟨g, hg, _⟩ := existsUnique_smul hx.symm
  have hxcomp : connectedComponent (g • a) = connectedComponent b := by
    rw [hg]
    exact (connectedComponent_eq x.property).symm
  have hset : connectedComponent b = g • connectedComponent a := by
    apply Set.Subset.antisymm
    · intro y hy
      have hmem : g⁻¹ • y ∈ connectedComponent a := by
        have h := (continuous_const_smul g⁻¹).mapsTo_connectedComponent (g • a)
        rw [hxcomp] at h
        simpa using h hy
      exact ⟨g⁻¹ • y, hmem, by simp⟩
    · change (fun y ↦ g • y) '' connectedComponent a ⊆ connectedComponent b
      simpa only [hxcomp] using (continuous_const_smul g).image_connectedComponent_subset a
  exact Nat.card_congr (MulAction.stabilizerEquivStabilizer hset).toEquiv

end ComplexGeometry.CanonicalRoot
