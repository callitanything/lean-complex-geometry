module

import ComplexGeometry.LineBundle.Projection.FiniteCover
public import ComplexGeometry.LineBundle.Canonical.Basic

/-!
# Dimension of sections of a pulled-back line bundle

Compactness downstairs suffices for the dimension formula, since each
summand is finite dimensional. No compactness instance upstairs is required.
-/

@[expose] public noncomputable section

open Function TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry.LineCocycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X Y : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
  {π : X → Y} {G ι : Type*} [Group G] [Finite G]
  {A : G → X → X} {χ : G →* ℂˣ} {w : X → ℂ}
  (L : LineCocycle E Y ι)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ Y] in
/-- Pullback by a surjection cannot lower the number of independent sections
when the source is a compact Hausdorff manifold. -/
theorem finrank_le_pullback {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [TopologicalSpace Z] [ChartedSpace F Z]
    [IsManifold 𝓘(ℂ, F) ∞ Z] [T2Space Z] [CompactSpace Z]
    {f : Z → Y} (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ f) (hs : Surjective f) :
    Module.finrank ℂ L.sections ≤ Module.finrank ℂ (L.pullback hf).sections := by
  let := (L.pullback hf).finiteDimensional_sections
  exact LinearMap.finrank_le_finrank_of_injective (L.pullbackSections_injective hf hs)

variable (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) (hs : Surjective π)
  (ha : ∀ g, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (A g)) (hover : ∀ g, π ∘ A g = π)
  (ht : ∀ x y, π x = π y → ∃ g, A g x = y)
  (hw : w ∈ canonicalPower E X 1) (hw₀ : ∀ x, w x ≠ 0)
  (hχ : ∀ g, powerPullback E (A g) 1 w = (χ g : ℂ) • w)
  (ha₁ : ∀ x, A 1 x = x) (ham : ∀ g h x, A (g * h) x = A g (A h x)) (hinj : Injective χ)
  [T2Space Y] [CompactSpace Y]

include hs ha hover ht hw hw₀ hχ ha₁ ham hinj in
theorem finiteDimensional_pullback_sections :
    FiniteDimensional ℂ (L.pullback hπ.contMDiff).sections := by
  let : ∀ i : Fin (Nat.card G), FiniteDimensional ℂ (L.twist (-(i.val : ℤ))).sections :=
    fun i ↦ (L.twist (-(i.val : ℤ))).finiteDimensional_sections
  exact (L.twistedDecomposition hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj).symm.finiteDimensional

include hs ha hover ht hw hw₀ hχ ha₁ ham hinj in
theorem finrank_twistedDecomposition :
    Module.finrank ℂ (L.pullback hπ.contMDiff).sections =
      ∑ i : Fin (Nat.card G), Module.finrank ℂ (L.twist (-(i.val : ℤ))).sections := by
  let : ∀ i : Fin (Nat.card G), FiniteDimensional ℂ (L.twist (-(i.val : ℤ))).sections :=
    fun i ↦ (L.twist (-(i.val : ℤ))).finiteDimensional_sections
  calc
    _ = Module.finrank ℂ ((i : Fin (Nat.card G)) → (L.twist (-(i.val : ℤ))).sections) :=
      (L.twistedDecomposition hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj).finrank_eq
    _ = _ := Module.finrank_pi_fintype ℂ

include hs ha hover ht hw hw₀ hχ ha₁ ham hinj in
theorem exists_finrank_twist_gt {k : ℕ}
    (hk : Nat.card G * k < Module.finrank ℂ (L.pullback hπ.contMDiff).sections) :
    ∃ i : Fin (Nat.card G), k < Module.finrank ℂ (L.twist (-(i.val : ℤ))).sections := by
  rw [L.finrank_twistedDecomposition hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj] at hk
  by_contra hn
  push Not at hn
  have hsum : (∑ i : Fin (Nat.card G), Module.finrank ℂ (L.twist (-(i.val : ℤ))).sections) ≤
      ∑ _i : Fin (Nat.card G), k := Finset.sum_le_sum (fun i hi ↦ hn i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  change (∑ i : Fin (Nat.card G), Module.finrank ℂ (L.twist (-(i.val : ℤ))).sections) ≤ Nat.card G * k at hsum
  omega

include hs ha hover ht hw hw₀ hχ ha₁ ham hinj in
theorem exists_le_finrank_twist {k : ℕ}
    (hk : Nat.card G * k ≤ Module.finrank ℂ (L.pullback hπ.contMDiff).sections) :
    ∃ i : Fin (Nat.card G), k ≤ Module.finrank ℂ (L.twist (-(i.val : ℤ))).sections := by
  cases k with
  | zero =>
    have hd : 0 < Nat.card G := Nat.card_pos
    exact ⟨⟨0, hd⟩, Nat.zero_le _⟩
  | succ k =>
    have hd : 0 < Nat.card G := Nat.card_pos
    have hh : Nat.card G * k < Module.finrank ℂ (L.pullback hπ.contMDiff).sections := by
      rw [Nat.mul_succ] at hk
      omega
    obtain ⟨i, hi⟩ := L.exists_finrank_twist_gt hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj hh
    exact ⟨i, hi⟩

end ComplexGeometry.LineCocycle
