module

import ComplexGeometry.Manifold.Canonical.Cover.Components
import ComplexGeometry.Algebra.Character.CharacterOrder
public import ComplexGeometry.Manifold.Canonical.Ring.Order

/-!
# Detecting the canonical order by a continuous family of roots
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

theorem canonicalOrder_eq_of_root_character {E X Y G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ConnectedSpace X] [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [Group G] [MulAction G X] {p : X → Y} (hp : Continuous p) (hs : Surjective p)
    (hg : ∀ (g : G) x, p (g • x) = p x) (χ : G →* ℂˣ) [Finite χ.range]
    {v : X → ℂ} (hv : ∀ x, v x ≠ 0) (he : ∀ (g : G) x, v (g • x) = (χ g : ℂ) * v x)
    (hc : ∀ (x : X) (q : Y), p x ∈ (chartAt E q).source →
      ContinuousAt (fun z ↦ transition E (p z) q (p z) * v z) x)
    {s : Y → ℂ} (hmem : s ∈ canonicalPower E Y (orderOf χ : ℤ))
    (hpow : ∀ x, s (p x) = v x ^ orderOf χ) :
    canonicalOrder E Y = orderOf χ := by
  classical
  let n := orderOf χ
  have hn : 0 < n := by
    rw [show n = Nat.card χ.range from orderOf_character_eq_card_range χ]
    exact Nat.card_pos
  let : NeZero n := ⟨hn.ne'⟩
  have hsub : χ.range ≤ rootsOfUnity n ℂ := by
    rintro u ⟨g, rfl⟩
    apply (mem_rootsOfUnity _ _).2
    have h := congrArg (fun f : G →* ℂˣ ↦ f g) (pow_orderOf_eq_one χ)
    simpa only [MonoidHom.pow_apply, MonoidHom.one_apply] using h
  have hcard : Nat.card χ.range = Nat.card (rootsOfUnity n ℂ) := by
    rw [Complex.card_rootsOfUnity]
    exact (orderOf_character_eq_card_range χ).symm
  have hsurj : Surjective (Subgroup.inclusion hsub) :=
    ((Nat.bijective_iff_injective_and_card _).2
      ⟨Subgroup.inclusion_injective hsub, hcard⟩).2
  have hs0 : ∀ y, s y ≠ 0 := by
    intro y
    obtain ⟨x, rfl⟩ := hs y
    rw [hpow]
    exact pow_ne_zero _ (hv x)
  let t : canonicalPower E Y n := ⟨s, hmem⟩
  let F : X → CanonicalRoot t hn hs0 := fun x ↦ ⟨p x, v x, (hpow x).symm⟩
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply (CanonicalRoot.continuousAt_iff (p := p x) (mem_chart_source E (p x))).mpr
    exact ⟨hp.continuousAt, hc x (p x) (mem_chart_source E (p x))⟩
  have hFs : Surjective F := by
    intro r
    obtain ⟨x, hx⟩ := hs r.base
    obtain ⟨ζ, hζ, _⟩ := CanonicalRoot.existsUnique_smul (r := F x) (t := r) hx
    obtain ⟨u, hu⟩ := hsurj ζ
    obtain ⟨g, hg'⟩ := u.property
    refine ⟨g • x, ?_⟩
    apply CanonicalRoot.ext
    · exact (hg g x).trans hx
    · change v (g • x) = r.value
      rw [he]
      have hvζ := congrArg CanonicalRoot.value hζ
      change (ζ.val : ℂ) * v x = r.value at hvζ
      have hu' : χ g = ζ.val := by
        exact hg'.trans (congrArg Subtype.val hu)
      rw [hu']
      exact hvζ
  have hconnected : ConnectedSpace (CanonicalRoot t hn hs0) := by
    apply connectedSpace_iff_univ.mpr
    rw [← Set.range_eq_univ.mpr hFs]
    exact isConnected_range hF
  exact (CanonicalRoot.connectedSpace_iff_order.mp hconnected).symm

end ComplexGeometry
