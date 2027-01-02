module

import ComplexGeometry.Manifold.Canonical.Descent.StandardVolume
import ComplexGeometry.Manifold.Canonical.Descent.CyclicQuotient
import ComplexGeometry.Manifold.Quotient.CommonQuotient
public import ComplexGeometry.Manifold.Canonical.Ring.Order
public import ComplexGeometry.Manifold.Canonical.Ring.PowerTransfer
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Covering.Deck

/-!
# Free cyclic actions on a compact quotient with a standard volume form
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type u} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [CompactSpace X] [ConnectedSpace X] [T2Space X]

/-- The fixed-point condition, Jacobian and orbit relation are all tested
on the vector space where the action has an explicit lift. -/
theorem exists_cyclic_quotient_of_volume_lift {p : E → X}
    (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p) (hs : Surjective p)
    {w : X → ℂ} (hw : w ∈ canonicalPower E X 1) (h₀ : ∀ x, w x ≠ 0)
    (hv : powerPullback E p 1 w = 1)
    {g : E → E} (hg : ContDiff ℂ ∞ g) (he : ∀ x y, p x = p y → p (g x) = p (g y))
    {n : ℕ} (hn : 0 < n) (hf : ∀ k : ℕ, ∀ x, p (g^[k] x) = p x ↔ n ∣ k)
    {c : ℂ} (hj : ∀ x, jacobian g x = c) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ, E) ∞ Y) (π : X → Y),
      T2Space Y ∧ CompactSpace Y ∧ ConnectedSpace Y ∧ Surjective π ∧ IsCoveringMap π ∧
        IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π ∧
        (∀ x y, π (p x) = π (p y) ↔ ∃ k : ℕ, p (g^[k] x) = p y) ∧
        (∀ y, Nat.card {x // π x = y} = n) ∧
        Nonempty (Multiplicative (ZMod n) ≃* deck π) ∧ canonicalOrder E Y = orderOf c := by
  obtain ⟨s, hs'⟩ := hs.hasRightInverse
  let f := p ∘ g ∘ s
  have hl : f ∘ p = p ∘ g := funext fun x ↦ he _ _ (hs' (p x))
  have ha : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f := by
    apply contMDiff_of_comp_surjective_localDiffeomorph hp hs
    rw [hl]
    exact hp.contMDiff.comp (contMDiff_iff_contDiff.mpr hg)
  have hi : ∀ k : ℕ, ∀ x, f^[k] (p x) = p (g^[k] x) :=
    fun k x ↦ (show Semiconj p g f from fun z ↦ (congrFun hl z).symm).iterate_right k x |>.symm
  have hper (k : ℕ) (y : X) : f^[k] y = y ↔ n ∣ k := by
    obtain ⟨x, rfl⟩ := hs y
    rw [hi, hf]
  obtain ⟨Y, t, e, m, π, hT, hK, hC, hπ, hcov, hd, hrel, hdeg, hG, horder⟩ :=
    exists_free_cyclic_quotient ha hn hper
  refine ⟨Y, t, e, m, π, hT, hK, hC, hπ, hcov, hd, ?_, hdeg, hG,
    horder w hw h₀ c (powerPullback_standard_volume hp hs hv ha hg hl hj)⟩
  intro x y
  simp only [hrel, hi]

end ComplexGeometry
