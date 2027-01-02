module

import ComplexGeometry.Surface.Kodaira.Primary.PrimaryDescent
import ComplexGeometry.Surface.Kodaira.Order
public import ComplexGeometry.Manifold.Canonical.Cover.Unramified
public import ComplexGeometry.Surface.Kodaira.Group.Fundamental
public import ComplexGeometry.Surface.Kodaira.Tower
import ComplexGeometry.Manifold.Canonical.Cover.Components
import ComplexGeometry.Manifold.Canonical.Cover.CyclicCover
import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
import ComplexGeometry.Surface.EllipticBundle.Betti
import ComplexGeometry.Surface.EllipticBundle.Order

/-!
# Secondary Kodaira surfaces

A secondary surface has first Betti number one and canonical order
two, three, four or six. The connected cover in the exact canonical
order is primary, and every unramified primary cover factors through it.
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

universe u

variable {E X : Type*} {Y : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace E Y]

namespace IsPrimaryKodairaCover

variable [T2Space Y] [IsManifold 𝓘(ℂ, E) ∞ Y] {π : X → Y} (h : IsPrimaryKodairaCover E π)

include h

theorem canonicalOrder_dvd_card_fiber (y : Y) :
    canonicalOrder E Y ∣ Nat.card {x // π x = y} := by
  have := h.primary.1.manifold
  have := h.primary.1.compact
  have := h.primary.1.hausdorff
  have := h.primary.1.connected
  have := h.connectedSpace
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [h.primary.1.dimension]; decide)
  simpa only [h.primary.canonicalOrder_eq_one, one_mul] using
    canonicalOrder_dvd_mul_card_fiber h.localDiffeomorph y

theorem canonicalRoot_primary [FiniteDimensional ℂ E] {n : ℕ} {s : canonicalPower E Y n}
    {hn : 0 < n} {hs : ∀ y, s.val y ≠ 0} (hd : n = canonicalOrder E Y) :
    IsPrimaryKodairaSurface E (CanonicalRoot s hn hs) := by
  have := h.primary.1.manifold
  have := h.primary.1.compact
  have := h.primary.1.hausdorff
  have := h.primary.1.connected
  have := h.connectedSpace
  have := h.compactSpace
  obtain ⟨p, _, hsurj, hp, _⟩ := CanonicalRoot.exists_cover_lift
    (s := s) (hn := hn) (hs := hs) hd h.localDiffeomorph h.primary.canonicalOrder_eq_one
  have ht : IsPrimaryKodairaCover E p := ⟨h.primary, hp, hsurj⟩
  exact ht.isPrimaryKodairaSurface_iff.mpr CanonicalRoot.canonicalOrder_eq_one

end IsPrimaryKodairaCover

namespace IsSecondaryKodairaSurface

theorem firstBettiNumber_eq_one (h : IsSecondaryKodairaSurface E Y) :
    firstBettiNumber Y = 1 := by
  obtain ⟨hy, hn, X, _, _, hx, p, hp, hs⟩ := h
  have := hy.hausdorff
  have := hy.manifold
  have hc : IsPrimaryKodairaCover E p := ⟨hx, hp, hs⟩
  exact hc.firstBettiNumber_of_not_primary hn

theorem not_hasEllipticBundle (h : IsSecondaryKodairaSurface E Y) :
    ¬HasEllipticBundle E Y := by
  have := h.1.hausdorff
  intro ht
  have hb := ht.firstBettiNumber_cases
  rw [h.firstBettiNumber_eq_one] at hb
  norm_num at hb

variable [IsManifold 𝓘(ℂ, E) ∞ Y]

theorem canonicalOrder_cases (h : IsSecondaryKodairaSurface E Y) :
    canonicalOrder E Y = 2 ∨ canonicalOrder E Y = 3 ∨
      canonicalOrder E Y = 4 ∨ canonicalOrder E Y = 6 := by
  obtain ⟨hy, hn, X, _, _, hx, p, hp, hs⟩ := h
  have := hy.hausdorff
  have hc : IsPrimaryKodairaCover E p := ⟨hx, hp, hs⟩
  exact hc.canonicalOrder_of_not_primary hn

theorem twelve_mem_trivialDegrees (h : IsSecondaryKodairaSurface E Y) :
    12 ∈ trivialDegrees E Y := by
  rw [mem_trivialDegrees_iff_order_dvd]
  rcases h.canonicalOrder_cases with he|he|he|he <;> rw [he] <;> decide

theorem canonicalRoot_primary [FiniteDimensional ℂ E] (h : IsSecondaryKodairaSurface E Y)
    {n : ℕ} {s : canonicalPower E Y n} {hn : 0 < n} {hs : ∀ y, s.val y ≠ 0}
    (hd : n = canonicalOrder E Y) : IsPrimaryKodairaSurface E (CanonicalRoot s hn hs) := by
  obtain ⟨hy, _, X, _, _, hx, p, hp, hs'⟩ := h
  have := hy.hausdorff
  have hc : IsPrimaryKodairaCover E p := ⟨hx, hp, hs'⟩
  exact hc.canonicalRoot_primary hd

theorem exists_cyclic_primary_cover (h : IsSecondaryKodairaSurface E Y) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : ChartedSpace E Z)
      (_ : IsManifold 𝓘(ℂ, E) ∞ Z) (p : Z → Y),
      IsPrimaryKodairaCover E p ∧ IsCoveringMap p ∧
        (∀ y, Nat.card {z // p z = y} = canonicalOrder E Y) ∧
        IsCyclic (deck p) ∧ Nonempty (rootsOfUnity (canonicalOrder E Y) ℂ ≃* deck p) := by
  have := h.1.hausdorff
  have := h.1.compact
  have := h.1.connected
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [h.1.dimension]; decide)
  obtain ⟨g, hg, hs⟩ := mem_trivialDegrees_iff.mp
    ((mem_trivialDegrees_iff_order_dvd E Y (canonicalOrder E Y)).mpr (dvd_refl _))
  let s : canonicalPower E Y (canonicalOrder E Y) := ⟨g, hg⟩
  let Z := CanonicalRoot s h.canonicalOrder_pos hs
  let : ConnectedSpace Z := CanonicalRoot.connectedSpace_of_order rfl
  exact ⟨Z, inferInstance, inferInstance, inferInstance, CanonicalRoot.base,
    ⟨h.canonicalRoot_primary rfl, CanonicalRoot.isLocalDiffeomorph_base,
      CanonicalRoot.surjective_base⟩, CanonicalRoot.isCoveringMap_base, CanonicalRoot.card_fiber,
    CanonicalRoot.isCyclic_deck, ⟨CanonicalRoot.deckEquiv⟩⟩

end IsSecondaryKodairaSurface

end ComplexGeometry
