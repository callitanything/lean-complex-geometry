module

public import ComplexGeometry.Torus.Deck
import ComplexGeometry.Manifold.Quotient.CommonQuotient
public import ComplexGeometry.Manifold.Canonical.Cover.Unramified
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Topology.Covering.Deck
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
import ComplexGeometry.Manifold.Canonical.Cover.Components
import ComplexGeometry.Manifold.Canonical.Cover.CyclicCover
import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
public import ComplexGeometry.Torus.Basic
public import ComplexGeometry.Surface.TorusCover.TorusCoverOrder
public import ComplexGeometry.Torus.Lift
public import ComplexGeometry.Torus.TranslationProjection

/-!
# Recognizing a torus among surfaces covered by a torus

A surface admitting an unramified cover by a two-dimensional torus is itself
a torus exactly when its canonical bundle is trivial. In general its connected
canonical cover is a torus.
-/

@[expose] public section

open Function Module
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

universe u

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (Y : Type u) [TopologicalSpace Y] [ChartedSpace E Y]

local instance : ProperSpace E := FiniteDimensional.proper ℂ E

/-- A complex manifold biholomorphic to a full lattice quotient of its model space. -/
def IsComplexTorus : Prop :=
  ∃ (L : Submodule ℤ E) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
    Nonempty (AddAction.orbitRel.Quotient L E ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ Y)

/-- An unramified cover by a compact torus, with no regularity requirement
on the covering group. -/
def HasTorusCover : Prop :=
  ∃ (L : Submodule ℤ E) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
    ∃ π : AddAction.orbitRel.Quotient L E → Y,
      IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π ∧ Surjective π

variable {E Y}

theorem isComplexTorus_translationQuotient (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : IsComplexTorus E (AddAction.orbitRel.Quotient L E) :=
  ⟨L, inferInstance, inferInstance, ⟨Diffeomorph.refl _ _ _⟩⟩

theorem IsComplexTorus.hasTorusCover (h : IsComplexTorus E Y) : HasTorusCover E Y := by
  obtain ⟨L, hL, hl, ⟨e⟩⟩ := h
  exact ⟨L, hL, hl, e, e.isLocalDiffeomorph, e.surjective⟩

theorem HasTorusCover.compactSpace (h : HasTorusCover E Y) : CompactSpace Y := by
  obtain ⟨L, _, _, π, hπ, hs⟩ := h
  have := compactSpace_complexTorus L
  exact hs.compactSpace hπ.contMDiff.continuous

theorem HasTorusCover.connectedSpace (h : HasTorusCover E Y) : ConnectedSpace Y := by
  obtain ⟨L, _, _, π, hπ, hs⟩ := h
  exact hs.connectedSpace hπ.contMDiff.continuous

variable [IsManifold 𝓘(ℂ, E) ∞ Y]

theorem IsComplexTorus.canonicalOrder_eq_one (h : IsComplexTorus E Y) :
    canonicalOrder E Y = 1 := by
  obtain ⟨L, _, _, ⟨e⟩⟩ := h
  apply Nat.dvd_one.mp
  rw [← canonicalOrder_translationQuotient L]
  exact canonicalOrder_dvd_of_localDiffeomorph e.symm.isLocalDiffeomorph

variable [T2Space Y]

/-- Recover the torus by taking the full period lattice of the composite
projection from the vector space. -/
theorem HasTorusCover.isComplexTorus_iff (h : HasTorusCover E Y) (hE : finrank ℂ E = 2) :
    IsComplexTorus E Y ↔ canonicalOrder E Y = 1 := by
  refine ⟨IsComplexTorus.canonicalOrder_eq_one, fun hY ↦ ?_⟩
  have := h.connectedSpace
  obtain ⟨L, _, _, π, hπ, hs⟩ := h
  let p := π ∘ translationProjection L
  have hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p :=
    fun z ↦ ((isLocalDiffeomorph_translationProjection L) z).comp _ _ (hπ _)
  have ht : Surjective p := hs.comp (show Surjective (translationProjection L) from
    Quotient.mk_surjective)
  let L' := translationPeriods p
  let : DiscreteTopology L' := discrete_translationPeriods hp.isLocalHomeomorph
  have hl : IsZLattice ℝ L' := isZLattice_translationPeriods L
    (fun _ hv ↦ (periodic_translationProjection L hv).comp π)
  obtain ⟨e, _⟩ := exists_diffeomorph_of_same_fibers
    (isLocalDiffeomorph_translationProjection L') Quotient.mk_surjective hp ht
    (fun x y ↦ (translationProjection_eq_iff L').trans
      (torus_fiber_eq_iff_period L hπ hE hY x y).symm)
  exact ⟨L', inferInstance, hl, ⟨e⟩⟩

namespace HasTorusCover

theorem canonicalOrder_pos (h : HasTorusCover E Y) : 0 < canonicalOrder E Y := by
  have := h.connectedSpace
  obtain ⟨L, _, _, π, hπ, _⟩ := h
  exact canonicalOrder_pos_of_torus_cover L hπ

theorem kodairaDimension_eq_zero (h : HasTorusCover E Y) : kodairaDimension E Y = 0 := by
  have := h.connectedSpace
  have := h.compactSpace
  exact kodairaDimension_eq_zero_of_torsion E Y h.canonicalOrder_pos
    ((mem_trivialDegrees_iff_order_dvd E Y _).mpr (dvd_refl _))

theorem finrank_canonicalPower (h : HasTorusCover E Y) (m : ℤ) :
    finrank ℂ (canonicalPower E Y m) = if (canonicalOrder E Y : ℤ) ∣ m then 1 else 0 := by
  have := h.connectedSpace
  have := h.compactSpace
  exact finrank_canonicalPower_of_order E Y h.canonicalOrder_pos m

theorem canonicalOrder_of_not_torus (h : HasTorusCover E Y) (hE : finrank ℂ E = 2)
    (ht : ¬IsComplexTorus E Y) :
    canonicalOrder E Y = 2 ∨ canonicalOrder E Y = 3 ∨
      canonicalOrder E Y = 4 ∨ canonicalOrder E Y = 6 := by
  have hh := mt (h.isComplexTorus_iff hE).mpr ht
  have := h.connectedSpace
  obtain ⟨L, _, _, π, hπ, _⟩ := h
  exact (canonicalOrder_of_torus_surface_cover L hπ hE).resolve_left hh

theorem canonicalOrder_dvd_twelve (h : HasTorusCover E Y) (hE : finrank ℂ E = 2) :
    canonicalOrder E Y ∣ 12 := by
  have := h.connectedSpace
  obtain ⟨L, _, _, π, hπ, _⟩ := h
  rcases canonicalOrder_of_torus_surface_cover L hπ hE with e|e|e|e|e <;> rw [e] <;> decide

theorem twelve_mem_trivialDegrees (h : HasTorusCover E Y) (hE : finrank ℂ E = 2) :
    (12 : ℤ) ∈ trivialDegrees E Y := by
  apply (mem_trivialDegrees_iff_order_dvd E Y _).mpr
  exact_mod_cast h.canonicalOrder_dvd_twelve hE

theorem canonicalRoot_isComplexTorus (h : HasTorusCover E Y) (hE : finrank ℂ E = 2)
    {n : ℕ} {s : canonicalPower E Y n} {hn : 0 < n} {hs : ∀ y, s.val y ≠ 0}
    (hd : n = canonicalOrder E Y) : IsComplexTorus E (CanonicalRoot s hn hs) := by
  have := h.connectedSpace
  have := h.compactSpace
  obtain ⟨L, hL, hl, π, hπ, _⟩ := h
  have := compactSpace_complexTorus L
  obtain ⟨u, _, hu, hdif, _⟩ := CanonicalRoot.exists_cover_lift
    (s := s) (hn := hn) (hs := hs) hd hπ (canonicalOrder_translationQuotient L)
  have ht : HasTorusCover E (CanonicalRoot s hn hs) := ⟨L, hL, hl, u, hdif, hu⟩
  exact (ht.isComplexTorus_iff hE).mpr CanonicalRoot.canonicalOrder_eq_one

/-- The surface admits a cyclic torus cover in the exact canonical order.
This applies even if the given torus cover is not Galois. -/
theorem exists_cyclic_torus_cover (h : HasTorusCover E Y) (hE : finrank ℂ E = 2) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : ChartedSpace E X)
      (_ : IsManifold 𝓘(ℂ, E) ∞ X) (π : X → Y),
      T2Space X ∧ IsComplexTorus E X ∧ IsCoveringMap π ∧ Surjective π ∧
        IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π ∧
        (∀ y, Nat.card {x : X // π x = y} = canonicalOrder E Y) ∧
        IsCyclic (deck π) ∧ Nonempty (rootsOfUnity (canonicalOrder E Y) ℂ ≃* deck π) := by
  have := h.connectedSpace
  have := h.compactSpace
  obtain ⟨g, hg, hs⟩ := mem_trivialDegrees_iff.mp
    ((mem_trivialDegrees_iff_order_dvd E Y (canonicalOrder E Y)).mpr (dvd_refl _))
  let s : canonicalPower E Y (canonicalOrder E Y) := ⟨g, hg⟩
  let X := CanonicalRoot s h.canonicalOrder_pos hs
  let : ConnectedSpace X := CanonicalRoot.connectedSpace_of_order rfl
  exact ⟨X, inferInstance, inferInstance, inferInstance, CanonicalRoot.base, inferInstance,
    h.canonicalRoot_isComplexTorus hE rfl, CanonicalRoot.isCoveringMap_base,
    CanonicalRoot.surjective_base, CanonicalRoot.isLocalDiffeomorph_base, CanonicalRoot.card_fiber,
    CanonicalRoot.isCyclic_deck, ⟨CanonicalRoot.deckEquiv⟩⟩

end HasTorusCover

end ComplexGeometry
