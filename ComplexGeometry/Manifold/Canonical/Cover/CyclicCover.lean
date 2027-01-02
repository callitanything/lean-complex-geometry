module

import ComplexGeometry.Manifold.Canonical.Cover.Lift
import ComplexGeometry.Manifold.Canonical.Cover.Components
import ComplexGeometry.Manifold.Covering.Lift.LocalLift
public import ComplexGeometry.Manifold.Canonical.Descent.VolumeCharacter
public import ComplexGeometry.Topology.Covering.Deck.DeckAction
public import ComplexGeometry.Manifold.Canonical.Cover.Unramified
import ComplexGeometry.Manifold.Canonical.Section.PowerDescent
import ComplexGeometry.Manifold.Covering.FiniteCover
import ComplexGeometry.Topology.Map.LocalHomeomorphism.FiniteFibers

/-!
# The connected cyclic cover of a torsion canonical bundle

The cover in the exact order has deck group the group of roots of unity.
A local biholomorphism from a compact connected manifold lifts through the
projection exactly when its domain has trivial canonical bundle.
-/

@[expose] public noncomputable section

open Function Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
  {s : canonicalPower E M n} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}

namespace CanonicalRoot

instance instContinuousConstSMul : ContinuousConstSMul (rootsOfUnity n ℂ) (CanonicalRoot s hn hs) :=
  ⟨continuous_smul⟩

theorem isLocalDiffeomorph_smul (ζ : rootsOfUnity n ℂ) :
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (fun r : CanonicalRoot s hn hs ↦ ζ • r) :=
  isLocalDiffeomorph_of_lift isLocalDiffeomorph_base isLocalDiffeomorph_base
    (continuous_smul ζ) rfl

theorem powerPullback_volume_smul (ζ : rootsOfUnity n ℂ) :
    powerPullback E (fun r : CanonicalRoot s hn hs ↦ ζ • r) 1 volume.val =
      (ζ.val : ℂ) • volume.val := by
  funext r
  let a : CanonicalRoot s hn hs → CanonicalRoot s hn hs := fun t ↦ ζ • t
  have hj := mapJacobian_comp (isLocalDiffeomorph_smul ζ r).contMDiffAt
    (isLocalDiffeomorph_base (a r)).contMDiffAt
  have he : base ∘ a = base := rfl
  change mapJacobian E (base ∘ a) r (a r).base r =
    mapJacobian E base (a r) (a r).base (a r) * mapJacobian E a r (a r) r at hj
  rw [he, show (a r).base = r.base from rfl, mapJacobian_base (mem_chart_source E r),
    ← show (a r).base = r.base from rfl, mapJacobian_base (mem_chart_source E (a r)), one_mul] at hj
  change mapJacobian E a r (a r) r ^ (1 : ℤ) * (a r).value = (ζ.val : ℂ) * r.value
  rw [← hj, zpow_one, one_mul]
  exact value_smul _ _

/-- On a compact connected canonical cover the volume character is the
tautological inclusion of the roots of unity. -/
theorem volumeCharacter_eq_subtype [CompactSpace (CanonicalRoot s hn hs)]
    [ConnectedSpace (CanonicalRoot s hn hs)] :
    volumeCharacter (volume (s := s) (hn := hn) (hs := hs)).property value_ne_zero
      isLocalDiffeomorph_smul = (rootsOfUnity n ℂ).subtype := by
  apply MonoidHom.ext
  intro ζ
  apply (existsUnique_volume_multiplier (volume (s := s) (hn := hn) (hs := hs)).property
    value_ne_zero (isLocalDiffeomorph_smul ζ)).unique
  · exact powerPullback_eq_volumeCharacter _ _ _ _
  · exact powerPullback_volume_smul ζ

variable [T2Space M]

/-- Every deck transformation on the connected cover is multiplication by a
unique root of unity. -/
def deckEquiv [ConnectedSpace (CanonicalRoot s hn hs)] :
    rootsOfUnity n ℂ ≃* deck (base (s := s) (hn := hn) (hs := hs)) :=
  MulEquiv.ofBijective (toDeck base_smul) (bijective_toDeck isCoveringMap_base base_smul
    (fun _ _ ↦ existsUnique_smul))

theorem isCyclic_deck [ConnectedSpace (CanonicalRoot s hn hs)] :
    IsCyclic (deck (base (s := s) (hn := hn) (hs := hs))) := by
  let : NeZero n := ⟨hn.ne'⟩
  exact isCyclic_of_surjective deckEquiv deckEquiv.surjective

theorem card_deck [ConnectedSpace (CanonicalRoot s hn hs)] :
    Nat.card (deck (base (s := s) (hn := hn) (hs := hs))) = n := by
  let : NeZero n := ⟨hn.ne'⟩
  exact (Nat.card_congr deckEquiv.symm.toEquiv).trans (Complex.card_rootsOfUnity n)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {π : X → M}

omit [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] in
theorem existsUnique_smul_of_lifts [ConnectedSpace X] {u v : X → CanonicalRoot s hn hs}
    (hu : Continuous u) (hv : Continuous v) (he : base ∘ u = base ∘ v) :
    ∃! ζ : rootsOfUnity n ℂ, ∀ x, ζ • u x = v x :=
  existsUnique_smul_lift isCoveringMap_base base_smul (fun _ _ ↦ existsUnique_smul) hu hv he

omit [T2Space M] in
theorem exists_lift_iff [CompactSpace X] [PreconnectedSpace X]
    (s : canonicalPower E M n) (hn : 0 < n) (hs : ∀ x, s.val x ≠ 0)
    (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) :
    (∃ u : X → CanonicalRoot s hn hs,
      IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ u ∧ base ∘ u = π) ↔ canonicalOrder E X = 1 := by
  constructor
  · rintro ⟨u, hu, _⟩
    apply Nat.dvd_one.mp
    simpa only [canonicalOrder_eq_one] using canonicalOrder_dvd_of_localDiffeomorph hu
  · intro hX
    obtain ⟨u, hu, he⟩ := exists_continuous_lift (hn := hn) (hs := hs) hπ hX
    exact ⟨u, isLocalDiffeomorph_of_lift isLocalDiffeomorph_base hπ hu he, he⟩

/-- Any compact connected cover trivializing the canonical bundle factors
as a finite unramified cover of the connected canonical cover. -/
theorem exists_cover_lift [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [CompactSpace M] [ConnectedSpace M] (hd : n = canonicalOrder E M)
    (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) (hX : canonicalOrder E X = 1) :
    ∃ u : X → CanonicalRoot s hn hs, IsCoveringMap u ∧ Surjective u ∧
      IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ u ∧ base ∘ u = π := by
  let : ConnectedSpace (CanonicalRoot s hn hs) := connectedSpace_of_order hd
  obtain ⟨u, hu, he⟩ := (exists_lift_iff s hn hs hπ).mpr hX
  obtain ⟨d, hd', h⟩ := exists_finite_local_sheets hu
  have hl : HasLocalSheets E u d := h
  exact ⟨u, isCoveringMap_of_constant_card hu.isLocalHomeomorph hd' hl.card_fiber,
    surjective_of_compact_localDiffeomorph hu, hu, he⟩

end CanonicalRoot

universe u

section

variable (E : Type*) (M : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- A torsion canonical bundle is trivialized by a connected unramified cyclic
cover of degree its exact order. -/
theorem exists_cyclic_canonical_cover (h : 0 < canonicalOrder E M) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : ChartedSpace E X)
      (_ : IsManifold 𝓘(ℂ, E) ∞ X) (π : X → M),
      T2Space X ∧ CompactSpace X ∧ ConnectedSpace X ∧ IsCoveringMap π ∧ Surjective π ∧
        IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π ∧ canonicalOrder E X = 1 ∧
        (∀ y, Nat.card {x : X // π x = y} = canonicalOrder E M) ∧
        IsCyclic (deck π) ∧ Nonempty (rootsOfUnity (canonicalOrder E M) ℂ ≃* deck π) := by
  obtain ⟨g, hg, hs⟩ := mem_trivialDegrees_iff.mp
    ((mem_trivialDegrees_iff_order_dvd E M (canonicalOrder E M)).mpr (dvd_refl _))
  let s : canonicalPower E M (canonicalOrder E M) := ⟨g, hg⟩
  let X := CanonicalRoot s h hs
  let : ConnectedSpace X := CanonicalRoot.connectedSpace_of_order rfl
  exact ⟨X, inferInstance, inferInstance, inferInstance, CanonicalRoot.base, inferInstance,
    inferInstance, inferInstance, CanonicalRoot.isCoveringMap_base, CanonicalRoot.surjective_base,
    CanonicalRoot.isLocalDiffeomorph_base, CanonicalRoot.canonicalOrder_eq_one,
    CanonicalRoot.card_fiber, CanonicalRoot.isCyclic_deck, ⟨CanonicalRoot.deckEquiv⟩⟩

end

end ComplexGeometry
