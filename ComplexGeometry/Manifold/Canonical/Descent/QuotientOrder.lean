module

import ComplexGeometry.Algebra.Character.CharacterOrder
import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
import ComplexGeometry.Manifold.Quotient.DeckDescent
public import ComplexGeometry.Manifold.Canonical.Descent.VolumeCharacter
import ComplexGeometry.Manifold.Covering.Lift.LocalLift
public import Mathlib.Topology.Covering.Deck
public import ComplexGeometry.Manifold.Canonical.Ring.Order
import ComplexGeometry.Manifold.Canonical.Ring.Torsion
import ComplexGeometry.Manifold.Canonical.Section.PowerDescent
import ComplexGeometry.Manifold.Canonical.Section.PowerIdentity

/-!
# The canonical order of an unramified quotient

Suppose a compact connected manifold carries a holomorphic volume form
and a group acts by biholomorphisms transitively in each fiber. A canonical
power on the quotient is trivial exactly when the corresponding power of
the character on the volume form is trivial. Its order is the size of the
image of this character, even if the action is not faithful.
-/

public section

open Function Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [CompactSpace X] [ConnectedSpace X] {w : X → ℂ}
  (hw : w ∈ canonicalPower E X 1) (h₀ : ∀ x, w x ≠ 0)
  {G : Type*} [Group G] [MulAction G X]
  (ha : ∀ g : G, IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (fun x : X ↦ g • x))
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
  {π : X → Y} (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) (hs : Surjective π)
  (hp : ∀ (g : G) (x : X), π (g • x) = π x)
  (ht : ∀ x y, π x = π y → ∃ g : G, g • x = y)

include hπ hs hp ht in
theorem mem_trivialDegrees_iff_volumeCharacter (m : ℤ) :
    m ∈ trivialDegrees E Y ↔ volumeCharacter hw h₀ ha ^ m = 1 := by
  have hwm : w ^ m ∈ canonicalPower E X m := by
    simpa only [one_mul] using zpow_mem_canonicalPower hw h₀ m
  have hdesc := exists_power_descent_iff_invariant hπ hs (fun g : G ↦ (fun x : X ↦ g • x))
    (fun g ↦ (ha g).contMDiff) (fun g ↦ funext (hp g)) ht hwm
  rw [← volume_invariant_iff, ← hdesc, mem_trivialDegrees_iff]
  constructor
  · rintro ⟨f, hf, hne⟩
    have hv : ∀ x, powerPullback E π m f x ≠ 0 := fun x ↦ mul_ne_zero
      (zpow_ne_zero _ (mapJacobian_ne_zero (hπ x) (mem_chart_source E x)
        (mem_chart_source E (π x)))) (hne _)
    obtain ⟨c, hc⟩ := proportional_to_frame hwm (powerPullback_mem hπ hf) hv
    have he : powerPullback E π m (c • f) = w ^ m := by
      rw [← hc]
      funext x
      simp only [powerPullback, Pi.smul_apply, smul_eq_mul, mul_left_comm c]
    exact ⟨c • f, ⟨(canonicalPower E Y m).smul_mem c hf, he⟩,
      fun _ hk ↦ powerPullback_injective hπ hs m (hk.2.trans he.symm)⟩
  · rintro ⟨f, ⟨hf, he⟩, _⟩
    refine ⟨f, hf, fun y hy ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hs y
    apply zpow_ne_zero m (h₀ x)
    change (w ^ m) x = 0
    rw [← he, powerPullback, hy, mul_zero]

include hπ hs hp ht in
theorem canonicalOrder_eq_orderOf_volumeCharacter :
    canonicalOrder E Y = orderOf (volumeCharacter hw h₀ ha) := by
  have hd (n : ℕ) : canonicalOrder E Y ∣ n ↔ orderOf (volumeCharacter hw h₀ ha) ∣ n := by
    have he := mem_trivialDegrees_iff_volumeCharacter hw h₀ ha hπ hs hp ht (n : ℤ)
    rw [mem_trivialDegrees_iff_order_dvd] at he
    exact_mod_cast he.trans (orderOf_dvd_iff_zpow_eq_one (x := volumeCharacter hw h₀ ha)).symm
  exact Nat.dvd_antisymm ((hd _).mpr (dvd_refl _)) ((hd _).mp (dvd_refl _))

include hπ hs hp ht in
theorem canonicalOrder_eq_card_volumeCharacter :
    canonicalOrder E Y = Nat.card (volumeCharacter hw h₀ ha).range :=
  (canonicalOrder_eq_orderOf_volumeCharacter hw h₀ ha hπ hs hp ht).trans
    (orderOf_character_eq_card_range _)

include hπ hs hp ht in
theorem canonicalOrder_eq_orderOf_generator (g : G) (hg : ∀ a : G, ∃ k : ℤ, g ^ k = a) :
    canonicalOrder E Y = orderOf (volumeCharacter hw h₀ ha g) :=
  (canonicalOrder_eq_orderOf_volumeCharacter hw h₀ ha hπ hs hp ht).trans
    (orderOf_character_eq_of_generator _ g hg)


include hπ hs hp ht in
theorem finrank_canonicalPower_of_volumeCharacter [T2Space X] [T2Space Y] (m : ℤ) :
    finrank ℂ (canonicalPower E Y m) =
      if (orderOf (volumeCharacter hw h₀ ha) : ℤ) ∣ m then 1 else 0 := by
  have : ConnectedSpace Y := hs.connectedSpace hπ.contMDiff.continuous
  have : CompactSpace Y := hs.compactSpace hπ.contMDiff.continuous
  have hx := (canonicalOrder_eq_one_iff E X).mpr (mem_trivialDegrees_iff.mpr ⟨w, hw, h₀⟩)
  have hy : 0 < canonicalOrder E Y := Nat.pos_of_ne_zero (fun hy ↦ one_ne_zero
    (hx.symm.trans ((canonicalOrder_eq_zero_iff_of_compact_localDiffeomorph hπ).mpr hy)))
  rw [finrank_canonicalPower_of_order E Y hy, canonicalOrder_eq_orderOf_volumeCharacter
    hw h₀ ha hπ hs hp ht]

omit [FiniteDimensional ℂ E] [CompactSpace X] [ConnectedSpace X]
    [IsManifold 𝓘(ℂ, E) ∞ X] [IsManifold 𝓘(ℂ, E) ∞ Y] in
theorem isLocalDiffeomorph_deck
    (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) (γ : deck π) :
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (fun x : X ↦ γ • x) :=
  isLocalDiffeomorph_of_lift hπ hπ (continuous_const_smul γ) (deck.comp_eq γ)

include hs in
theorem canonicalOrder_eq_deck_image
    (ht : ∀ x y, π x = π y → ∃ γ : deck π, γ • x = y) :
    canonicalOrder E Y =
      Nat.card (volumeCharacter hw h₀ (isLocalDiffeomorph_deck hπ)).range :=
  canonicalOrder_eq_card_volumeCharacter hw h₀ _ hπ hs deck.proj_smul ht

end ComplexGeometry
