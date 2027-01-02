module

import ComplexGeometry.Manifold.Quotient.DeckDescent
import ComplexGeometry.Manifold.Canonical.Section.PowerModule
public import ComplexGeometry.Manifold.Canonical.Ring.PowerTransfer
import ComplexGeometry.Manifold.Canonical.Section.PowerOperations

/-!
# Holomorphic functions of a given weight

For a family of deck transformations and an equivariant volume form, functions
of weight `i` upstairs correspond to sections of the `(-i)`th canonical power
downstairs. The chosen volume form and its transformation law are explicit.
Neither compactness nor connectedness is required.
-/

@[expose] public noncomputable section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E X Y G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]

variable [Group G]

/-- The common eigenspace of the pullbacks of functions along `A g`.
We use a family of maps so the same formula applies to invariant open subsets. -/
def weightFunctions (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    (A : G → X → X) (χ : G →* ℂˣ) (i : ℤ) : Submodule ℂ (X → ℂ) where
  carrier := {u | u ∈ canonicalPower E X 0 ∧ ∀ g x, u (A g x) = (χ g : ℂ) ^ i * u x}
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    exact ⟨Submodule.add_mem _ hu hv, fun g x ↦ by simp [hu' g x, hv' g x, mul_add]⟩
  smul_mem' := by
    rintro c u ⟨hu, hu'⟩
    exact ⟨Submodule.smul_mem _ c hu, fun g x ↦ by simp [hu' g x, mul_left_comm]⟩

variable {A : G → X → X} {χ : G →* ℂˣ} {i j : ℤ} {u v : X → ℂ}

theorem mem_weightFunctions_iff :
    u ∈ weightFunctions E A χ i ↔
      ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ u ∧ ∀ g x, u (A g x) = (χ g : ℂ) ^ i * u x := by
  change (u ∈ canonicalPower E X 0 ∧ _) ↔ _
  rw [mem_canonicalPower_zero_iff]

theorem mul_mem_weightFunctions (hu : u ∈ weightFunctions E A χ i)
    (hv : v ∈ weightFunctions E A χ j) : u * v ∈ weightFunctions E A χ (i + j) := by
  rw [mem_weightFunctions_iff] at hu hv ⊢
  refine ⟨hu.1.mul hv.1, ?_⟩
  intro g x
  simp only [Pi.mul_apply, hu.2 g x, hv.2 g x, zpow_add₀ (Units.ne_zero (χ g))]
  ring

/-- Equivariant precomposition on holomorphic functions. -/
def weightFunctions.precomp {B : G → Y → Y} {φ : Y → X}
    (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ) (he : ∀ g, φ ∘ B g = A g ∘ φ)
    (χ : G →* ℂˣ) (i : ℤ) : weightFunctions E A χ i →ₗ[ℂ] weightFunctions E B χ i where
  toFun u := ⟨u.val ∘ φ, by
    have hu := mem_weightFunctions_iff.mp u.property
    rw [mem_weightFunctions_iff]
    refine ⟨hu.1.comp hφ, ?_⟩
    intro g y
    change u.val (φ (B g y)) = _
    rw [show φ (B g y) = A g (φ y) from congr_fun (he g) y]
    exact hu.2 g (φ y)
  ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [FiniteDimensional ℂ E] {π : X → Y} {w : X → ℂ}

theorem mul_volume_zpow_mem_weightFunctions
    (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π)
    (ha : ∀ g, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (A g))
    (hover : ∀ g, π ∘ A g = π) (hw : w ∈ canonicalPower E X 1) (hw₀ : ∀ x, w x ≠ 0)
    (hχ : ∀ g, powerPullback E (A g) 1 w = (χ g : ℂ) • w)
    {s : Y → ℂ} (hs : s ∈ canonicalPower E Y (-i)) :
    powerPullback E π (-i) s * w ^ i ∈ weightFunctions E A χ i := by
  have hm : powerPullback E π (-i) s * w ^ i ∈ canonicalPower E X 0 := by
    simpa using mul_mem_canonicalPower (powerPullback_mem hπ hs) (zpow_mem_canonicalPower hw hw₀ i)
  refine (mem_weightFunctions_iff).2 ⟨mem_canonicalPower_zero_iff.mp hm, ?_⟩
  intro g x
  have hc := congr_fun (hχ g) x
  simp only [powerPullback, Pi.smul_apply, smul_eq_mul, zpow_one] at hc
  have hj : mapJacobian E (A g) x (A g x) x ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hc
    exact (mul_ne_zero (Units.ne_zero (χ g)) (hw₀ x)) hc.symm
  have hq := congr_fun ((powerPullback_comp (ha g) (fun x => (hπ x).contMDiffAt) (-i) s).symm.trans
    (congrArg (fun a => powerPullback E a (-i) s) (hover g))) x
  simp only [powerPullback] at hq
  have hq' : (powerPullback E π (-i) s) (A g x) =
      mapJacobian E (A g) x (A g x) x ^ i * (powerPullback E π (-i) s) x := by
    change _ at hq
    rw [zpow_neg] at hq
    have hn := zpow_ne_zero i hj
    field_simp at hq
    simpa only [powerPullback, mul_assoc] using hq
  have hc' := congrArg (fun z : ℂ => z ^ i) hc
  rw [mul_zpow, mul_zpow] at hc'
  simp only [Pi.mul_apply, Pi.pow_apply, hq']
  calc
    _ = (mapJacobian E (A g) x (A g x) x ^ i * w (A g x) ^ i) *
        powerPullback E π (-i) s x := by ring
    _ = _ := by rw [hc']; ring

/-- Pull back and multiply by the chosen power of the frame. -/
def powerToWeight (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π)
    (ha : ∀ g, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (A g))
    (hover : ∀ g, π ∘ A g = π) (hw : w ∈ canonicalPower E X 1) (hw₀ : ∀ x, w x ≠ 0)
    (hχ : ∀ g, powerPullback E (A g) 1 w = (χ g : ℂ) • w) (i : ℤ) :
    canonicalPower E Y (-i) →ₗ[ℂ] weightFunctions E A χ i where
  toFun s := ⟨powerPullback E π (-i) s.val * w ^ i,
    mul_volume_zpow_mem_weightFunctions hπ ha hover hw hw₀ hχ s.property⟩
  map_add' := by
    intro a b
    ext x
    simp [powerPullback, add_mul, mul_add]
  map_smul' := by
    intro c a
    ext x
    simp [powerPullback, mul_left_comm]; ring

variable (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) (hs : Surjective π)
  (ha : ∀ g, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (A g)) (hover : ∀ g, π ∘ A g = π)
  (ht : ∀ x y, π x = π y → ∃ g, A g x = y)
  (hw : w ∈ canonicalPower E X 1) (hw₀ : ∀ x, w x ≠ 0)
  (hχ : ∀ g, powerPullback E (A g) 1 w = (χ g : ℂ) • w)

include hπ hs ha hover ht hw hw₀ hχ in
theorem existsUnique_power_of_weight (hu : u ∈ weightFunctions E A χ i) :
    ∃! s : Y → ℂ, s ∈ canonicalPower E Y (-i) ∧ powerPullback E π (-i) s = u * w ^ (-i) := by
  have hf : u * w ^ (-i) ∈ canonicalPower E X (-i) := by
    simpa using mul_mem_canonicalPower ((mem_weightFunctions_iff.mp hu).1 |> mem_canonicalPower_zero_iff.mpr)
      (zpow_mem_canonicalPower hw hw₀ (-i))
  apply (exists_power_descent_iff_invariant hπ hs A ha hover ht hf).2
  intro g
  funext x
  have hc := congr_fun (hχ g) x
  simp only [powerPullback, Pi.smul_apply, smul_eq_mul, zpow_one] at hc
  have he := (mem_weightFunctions_iff.mp hu).2 g x
  simp only [powerPullback, Pi.mul_apply, Pi.pow_apply, he]
  calc
    _ = u x * ((χ g : ℂ) ^ i *
        ((mapJacobian E (A g) x (A g x) x * w (A g x)) ^ (-i))) := by
          rw [mul_zpow]
          ring
    _ = u x * w x ^ (-i) := by
      rw [hc, mul_zpow, zpow_neg]
      have hn : (χ g : ℂ) ^ i ≠ 0 := zpow_ne_zero i (Units.ne_zero (χ g))
      field_simp

include hs ht in
theorem powerToWeight_bijective (i : ℤ) :
    Bijective (powerToWeight hπ ha hover hw hw₀ hχ i) := by
  constructor
  · intro a b hab
    apply Subtype.ext
    apply powerPullback_injective hπ hs (-i)
    funext x
    have he := congr_fun (congrArg Subtype.val hab) x
    change (powerPullback E π (-i) a.val * w ^ i) x =
      (powerPullback E π (-i) b.val * w ^ i) x at he
    simp only [Pi.mul_apply, Pi.pow_apply] at he
    exact mul_right_cancel₀ (zpow_ne_zero i (hw₀ x)) he
  · intro a
    obtain ⟨s, ⟨hsm, he⟩, _⟩ := existsUnique_power_of_weight hπ hs ha hover ht hw hw₀ hχ a.property
    refine ⟨⟨s, hsm⟩, ?_⟩
    apply Subtype.ext
    change powerPullback E π (-i) s * w ^ i = a.val
    rw [he]
    funext x
    simp only [Pi.mul_apply, Pi.pow_apply, zpow_neg, Pi.inv_apply]
    have hn := zpow_ne_zero i (hw₀ x)
    field_simp

/-- Descent, in the direction from a weight space to a power on the base. -/
def weightDescent (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) (hs : Surjective π)
    (ha : ∀ g, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (A g)) (hover : ∀ g, π ∘ A g = π)
    (ht : ∀ x y, π x = π y → ∃ g, A g x = y)
    (hw : w ∈ canonicalPower E X 1) (hw₀ : ∀ x, w x ≠ 0)
    (hχ : ∀ g, powerPullback E (A g) 1 w = (χ g : ℂ) • w) (i : ℤ) :
    weightFunctions E A χ i ≃ₗ[ℂ] canonicalPower E Y (-i) :=
  (LinearEquiv.ofBijective _ (powerToWeight_bijective hπ hs ha hover ht hw hw₀ hχ i)).symm

theorem powerPullback_weightDescent (u : weightFunctions E A χ i) :
    powerPullback E π (-i) (weightDescent hπ hs ha hover ht hw hw₀ hχ i u).val =
      u.val * w ^ (-i) := by
  have he := congrArg Subtype.val
    ((LinearEquiv.symm_apply_apply (weightDescent hπ hs ha hover ht hw hw₀ hχ i) u))
  change powerPullback E π (-i) (weightDescent hπ hs ha hover ht hw hw₀ hχ i u).val * w ^ i = u.val at he
  funext x
  have hx := congr_fun he x
  simp only [Pi.mul_apply, Pi.pow_apply] at hx ⊢
  rw [zpow_neg]
  have hn := zpow_ne_zero i (hw₀ x)
  field_simp
  exact hx

theorem weightDescent_symm_apply (s : canonicalPower E Y (-i)) :
    ((weightDescent hπ hs ha hover ht hw hw₀ hχ i).symm s).val =
      powerPullback E π (-i) s.val * w ^ i := by
  rfl

end ComplexGeometry
