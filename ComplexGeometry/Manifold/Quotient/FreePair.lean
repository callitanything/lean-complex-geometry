module

import ComplexGeometry.Algebra.GroupAction.PairIteration
public import ComplexGeometry.Manifold.Canonical.Ring.Order
public import ComplexGeometry.Manifold.Canonical.Ring.PowerTransfer
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Covering.Deck
import ComplexGeometry.Manifold.Canonical.Descent.QuotientOrder
import ComplexGeometry.Manifold.Quotient.FreeQuotient

/-!
# Holomorphic quotients by two commuting generators

The first generator scales a volume form and the second preserves it.
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type u} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]

theorem exists_free_pair_quotient {f g : X → X}
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f) (hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ g)
    (hc : Function.Commute f g) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hp : ∀ (k l : ℕ) (x : X), f^[k] (g^[l] x) = x ↔ n ∣ k ∧ m ∣ l) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ, E) ∞ Y) (π : X → Y),
      T2Space Y ∧ CompactSpace Y ∧ ConnectedSpace Y ∧ Surjective π ∧ IsCoveringMap π ∧
        IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π ∧
        (∀ x y, π x = π y ↔ ∃ k l : ℕ, f^[k] (g^[l] x) = y) ∧
        (∀ y, Nat.card {x // π x = y} = n * m) ∧
        Nonempty (Multiplicative (ZMod n × ZMod m) ≃* deck π) ∧
        ∀ (w : X → ℂ), w ∈ canonicalPower E X 1 → (∀ x, w x ≠ 0) →
          ∀ c : ℂ, powerPullback E f 1 w = c • w → powerPullback E g 1 w = w →
            canonicalOrder E Y = orderOf c := by
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero m := ⟨hm.ne'⟩
  let G := Multiplicative (ZMod n × ZMod m)
  obtain ⟨A, hA, hact⟩ := exists_pair_iteration_action f g hc hp
  let : MulAction G X := A
  let : IsCancelSMul G X := hA
  have hsmul (a : G) (x : X) : a • x = f^[a.toAdd.1.val] (g^[a.toAdd.2.val] x) := by
    have h := hact a.toAdd.1.val a.toAdd.2.val x
    simpa only [ZMod.natCast_zmod_val, Prod.mk.eta, ofAdd_toAdd] using h
  let : ContMDiffConstSMul 𝓘(ℂ, E) ∞ G X := ⟨fun a => by
    have he : (fun x : X => a • x) = f^[a.toAdd.1.val] ∘ g^[a.toAdd.2.val] := by
      funext x; exact hsmul a x
    rw [he]
    exact (hf.iterate _).comp (hg.iterate _)⟩
  let : ContinuousConstSMul G X := ⟨fun a => by
    have he : (fun x : X => a • x) = f^[a.toAdd.1.val] ∘ g^[a.toAdd.2.val] := by
      funext x; exact hsmul a x
    rw [he]
    exact ((hf.iterate _).comp (hg.iterate _)).continuous⟩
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
    · rintro ⟨a, ha⟩
      exact ⟨a.toAdd.1.val, a.toAdd.2.val, (hsmul a x).symm.trans ha⟩
    · rintro ⟨k, l, hh⟩
      exact ⟨Multiplicative.ofAdd ((k : ZMod n), (l : ZMod m)), (hact k l x).trans hh⟩
  · intro y
    rw [card_fiber_orbitProjection G y, Nat.card_congr (Multiplicative.toAdd : G ≃ ZMod n × ZMod m),
      Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  · intro w hw h₀ c hcf hcg
    let a : G := Multiplicative.ofAdd ((1 : ZMod n), (0 : ZMod m))
    let b : G := Multiplicative.ofAdd ((0 : ZMod n), (1 : ZMod m))
    have hfa : (fun x : X => a • x) = f := by
      funext x
      simpa [a] using hact 1 0 x
    have hgb : (fun x : X => b • x) = g := by
      funext x
      simpa [b] using hact 0 1 x
    have ha : ∀ a : G, IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (fun x : X => a • x) :=
      isLocalDiffeomorph_smul_of_quotient G
    let χ := volumeCharacter hw h₀ ha
    have hχa : (χ a : ℂ) = c := by
      obtain ⟨x⟩ := (inferInstance : Nonempty X)
      apply mul_right_cancel₀ (h₀ x)
      have hh := congrFun (powerPullback_eq_volumeCharacter hw h₀ ha a) x
      rw [hfa, hcf] at hh
      simpa only [Pi.smul_apply, smul_eq_mul] using hh.symm
    have hχb : χ b = 1 := by
      apply Units.ext
      obtain ⟨x⟩ := (inferInstance : Nonempty X)
      apply mul_right_cancel₀ (h₀ x)
      have hh := congrFun (powerPullback_eq_volumeCharacter hw h₀ ha b) x
      rw [hgb, hcg] at hh
      simpa only [Pi.smul_apply, smul_eq_mul, Units.val_one, one_mul] using hh.symm
    have hχ (d : G) : χ d = χ a ^ d.toAdd.1.val := by
      have hd' : a ^ d.toAdd.1.val * b ^ d.toAdd.2.val = d := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_mul, toAdd_pow, toAdd_pow]
        apply Prod.ext
        · simp [a, b]
        · simp [a, b]
      calc
        χ d = χ (a ^ d.toAdd.1.val * b ^ d.toAdd.2.val) := congrArg χ hd'.symm
        _ = χ a ^ d.toAdd.1.val := by simp [hχb]
    have hord : orderOf χ = orderOf (χ a) := by
      apply Nat.dvd_antisymm
      · apply orderOf_dvd_of_pow_eq_one
        apply MonoidHom.ext
        intro d
        simp only [MonoidHom.pow_apply, MonoidHom.one_apply]
        rw [hχ d, ← pow_mul, Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
      · apply orderOf_dvd_of_pow_eq_one
        have hh := congrArg (fun ψ : G →* ℂˣ => ψ a) (pow_orderOf_eq_one χ)
        simpa only [MonoidHom.pow_apply, MonoidHom.one_apply] using hh
    rw [canonicalOrder_eq_orderOf_volumeCharacter hw h₀ ha hd hs (orbitProjection_smul G)
      (fun _ _ => (orbitProjection_eq_iff G).mp), hord, ← orderOf_units, hχa]

end ComplexGeometry
