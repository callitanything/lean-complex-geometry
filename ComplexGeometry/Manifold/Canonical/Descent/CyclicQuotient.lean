module

import ComplexGeometry.Manifold.Quotient.FreeQuotient
import ComplexGeometry.Manifold.Canonical.Descent.QuotientOrder
import ComplexGeometry.Algebra.GroupAction.CyclicIteration
public import ComplexGeometry.Manifold.Canonical.Ring.Order
public import ComplexGeometry.Manifold.Canonical.Ring.PowerTransfer
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Topology.Covering.Deck

/-!
# Free cyclic quotients and the canonical bundle

A holomorphic self-map with the same finite least period at each point
defines a complex manifold quotient. If the domain has a volume form, the
canonical order downstairs is the order of the multiplier of the generator.
-/

public section

open Function
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type u} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]

theorem canonicalOrder_of_orbit_generator {G : Type*} [Group G] [Finite G]
    [MulAction G X] [IsCancelSMul G X] [ContinuousConstSMul G X]
    [ContMDiffConstSMul 𝓘(ℂ, E) ∞ G X] (g : G) (hg : ∀ a : G, ∃ k : ℤ, g ^ k = a)
    {w : X → ℂ} (hw : w ∈ canonicalPower E X 1) (h₀ : ∀ x, w x ≠ 0)
    {c : ℂ} (hc : powerPullback E (fun x : X ↦ g • x) 1 w = c • w) :
    canonicalOrder E (MulAction.orbitRel.Quotient G X) = orderOf c := by
  have ha : ∀ a : G, IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (fun x : X ↦ a • x) :=
    isLocalDiffeomorph_smul_of_quotient G
  have hc' : (volumeCharacter hw h₀ ha g : ℂ) = c := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact mul_right_cancel₀ (h₀ x) (congrFun
      ((powerPullback_eq_volumeCharacter hw h₀ ha g).symm.trans hc) x)
  rw [canonicalOrder_eq_orderOf_generator hw h₀ ha (isLocalDiffeomorph_orbitProjection G)
    Quotient.mk_surjective (orbitProjection_smul G)
    (fun _ _ ↦ (orbitProjection_eq_iff G).mp) g hg, ← orderOf_units, hc']

/-- Existence with explicit fibers, covering degree, deck group and the
order formula for every holomorphic volume form upstairs. -/
theorem exists_free_cyclic_quotient {f : X → X} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f)
    {n : ℕ} (hn : 0 < n) (hp : ∀ k : ℕ, ∀ x, f^[k] x = x ↔ n ∣ k) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ, E) ∞ Y) (π : X → Y),
      T2Space Y ∧ CompactSpace Y ∧ ConnectedSpace Y ∧ Surjective π ∧ IsCoveringMap π ∧
        IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π ∧
        (∀ x y, π x = π y ↔ ∃ k : ℕ, f^[k] x = y) ∧
        (∀ y, Nat.card {x // π x = y} = n) ∧
        Nonempty (Multiplicative (ZMod n) ≃* deck π) ∧
        ∀ (w : X → ℂ), w ∈ canonicalPower E X 1 → (∀ x, w x ≠ 0) →
          ∀ c : ℂ, powerPullback E f 1 w = c • w → canonicalOrder E Y = orderOf c := by
  let : NeZero n := ⟨hn.ne'⟩
  let G := Multiplicative (ZMod n)
  have h : ∀ x, IsPeriodicPt f n x := fun x ↦ (hp n x).mpr (dvd_refl _)
  let : MulAction G X := cyclicIterationAction h
  let : IsCancelSMul G X := cyclicIteration_free h (fun k x ↦ (hp k x).mp)
  let : ContMDiffConstSMul 𝓘(ℂ, E) ∞ G X := ⟨fun g ↦ hf.iterate g.toAdd.val⟩
  let : ContinuousConstSMul G X := ⟨fun g ↦ (hf.iterate g.toAdd.val).continuous⟩
  let Y := MulAction.orbitRel.Quotient G X
  let π : X → Y := orbitProjection G
  have hd : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π := isLocalDiffeomorph_orbitProjection G
  have hs : Surjective π := Quotient.mk_surjective
  refine ⟨Y, inferInstance, inferInstance, inferInstance, π, inferInstance,
    hs.compactSpace hd.contMDiff.continuous, hs.connectedSpace hd.contMDiff.continuous, hs,
    isCoveringMap_orbitProjection G, hd, ?_, ?_, ⟨orbitDeckEquiv G⟩, ?_⟩
  · intro x y
    rw [show π = orbitProjection G from rfl, orbitProjection_eq_iff G]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g.toAdd.val, hg⟩
    · rintro ⟨k, hk⟩
      exact ⟨Multiplicative.ofAdd (k : ZMod n), (cyclicIteration_smul_natCast h k x).trans hk⟩
  · intro y
    exact (card_fiber_orbitProjection G y).trans ((Nat.card_congr
      (Multiplicative.toAdd : G ≃ ZMod n)).trans (Nat.card_zmod n))
  · intro w hw h₀ c hc
    apply canonicalOrder_of_orbit_generator (Multiplicative.ofAdd (1 : ZMod n))
      exists_power_of_zmod_generator hw h₀
    rwa [cyclicIteration_smul_one h]

end ComplexGeometry
