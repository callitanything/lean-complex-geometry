module

public import ComplexGeometry.Manifold.SectionWeight.WeightExpansion
public import ComplexGeometry.Manifold.SectionWeight.WeightRestriction
import ComplexGeometry.Manifold.Canonical.Section.PowerOperations

/-!
# Decomposing functions on inverse images of opens

The finite family on the right has one term for each power of the given
faithful character. The inverse formula proves compatibility with both
restriction and multiplication by functions on the base.
-/

@[expose] public noncomputable section

open Function TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E X Y G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
  [Group G] {π : X → Y} {A : G → X → X} {χ : G →* ℂˣ} {w : X → ℂ}

variable [Finite G] [FiniteDimensional ℂ E]

/-- On every open, holomorphic functions upstairs are a finite direct sum of
sections of inverse canonical powers. A finite sum is presented as a product. -/
def powerDecompositionOn (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) (hs : Surjective π)
    (ha : ∀ g, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (A g)) (hover : ∀ g, π ∘ A g = π)
    (ht : ∀ x y, π x = π y → ∃ g, A g x = y)
    (hw : w ∈ canonicalPower E X 1) (hw₀ : ∀ x, w x ≠ 0)
    (hχ : ∀ g, powerPullback E (A g) 1 w = (χ g : ℂ) • w)
    (ha₁ : ∀ x, A 1 x = x) (ham : ∀ g h x, A (g * h) x = A g (A h x)) (hinj : Injective χ)
    (U : Opens Y) :
    canonicalPower E (openPreimage hπ U) 0 ≃ₗ[ℂ]
      ((i : Fin (Nat.card G)) → canonicalPower E U (-(i.val : ℤ))) :=
  (weightExpansion (contMDiff_openDeck hπ hover ha U)
    (fun x ↦ Subtype.ext (ha₁ x.val))
    (fun g k x ↦ Subtype.ext (ham g k x.val)) hinj).trans
      (LinearEquiv.piCongrRight fun i ↦ weightDescentOn hπ hs ha hover ht hw hw₀ hχ U (i.val : ℤ))

variable (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) (hs : Surjective π)
  (ha : ∀ g, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (A g)) (hover : ∀ g, π ∘ A g = π)
  (ht : ∀ x y, π x = π y → ∃ g, A g x = y)
  (hw : w ∈ canonicalPower E X 1) (hw₀ : ∀ x, w x ≠ 0)
  (hχ : ∀ g, powerPullback E (A g) 1 w = (χ g : ℂ) • w)
  (ha₁ : ∀ x, A 1 x = x) (ham : ∀ g h x, A (g * h) x = A g (A h x)) (hinj : Injective χ)
  {U V : Opens Y}

theorem powerDecompositionOn_apply (u : canonicalPower E (openPreimage hπ U) 0)
    (i : Fin (Nat.card G)) (x : openPreimage hπ U) :
    mapJacobian E π x.val (π x.val) x.val ^ (-(i.val : ℤ)) *
        (powerDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj U u i).val (openProjection hπ U x) =
      characterExpansion hinj (fun g ↦ u.val (openDeck hπ hover U g x)) i *
        w x.val ^ (-(i.val : ℤ)) := by
  let q := weightExpansion (contMDiff_openDeck hπ hover ha U)
    (fun x ↦ Subtype.ext (ha₁ x.val)) (fun g k x ↦ Subtype.ext (ham g k x.val)) hinj u i
  have he := congrFun (powerPullback_weightDescent
    (isLocalDiffeomorph_openProjection hπ U) (surjective_openProjection hπ hs U)
    (contMDiff_openDeck hπ hover ha U) (openProjection_comp_openDeck hπ hover U)
    (openDeck_transitive hπ hover ht U)
    (canonicalPowerToOpen (openPreimage hπ U) 1 ⟨w, hw⟩).property
    (fun x ↦ hw₀ x.val) (powerPullback_openDeck hπ hover ha hχ U) q) x
  simpa [powerPullback, mapJacobian_openProjection, q, weightExpansion_apply,
    powerDecompositionOn, weightDescentOn] using he

theorem powerDecompositionOn_symm_apply
    (s : (i : Fin (Nat.card G)) → canonicalPower E U (-(i.val : ℤ))) (x : openPreimage hπ U) :
    ((powerDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj U).symm s).val x =
      ∑ i : Fin (Nat.card G), mapJacobian E π x.val (π x.val) x.val ^ (-(i.val : ℤ)) *
        (s i).val (openProjection hπ U x) * w x.val ^ i.val := by
  change ((weightExpansion (contMDiff_openDeck hπ hover ha U)
    (fun x ↦ Subtype.ext (ha₁ x.val)) (fun g k x ↦ Subtype.ext (ham g k x.val)) hinj).symm
      (fun i ↦ (weightDescentOn hπ hs ha hover ht hw hw₀ hχ U (i.val : ℤ)).symm (s i))).val x = _
  rw [weightExpansion_symm_apply]
  apply Finset.sum_congr rfl
  intro i hi
  simpa only [zpow_natCast] using weightDescentOn_symm_apply hπ hs ha hover ht hw hw₀ hχ (s i) x

theorem powerDecompositionOn_restrict (h : V ≤ U)
    (u : canonicalPower E (openPreimage hπ U) 0) (i : Fin (Nat.card G)) :
    powerDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj V
        (canonicalPowerRestrict (openPreimage_mono hπ h) 0 u) i =
      canonicalPowerRestrict h (-(i.val : ℤ))
        (powerDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj U u i) := by
  change weightDescentOn hπ hs ha hover ht hw hw₀ hχ V (i.val : ℤ)
    (weightExpansion (contMDiff_openDeck hπ hover ha V)
      (fun x ↦ Subtype.ext (ha₁ x.val)) (fun g k x ↦ Subtype.ext (ham g k x.val)) hinj
      (canonicalPowerRestrict (openPreimage_mono hπ h) 0 u) i) = _
  let v := weightExpansion (contMDiff_openDeck hπ hover ha U)
    (fun x ↦ Subtype.ext (ha₁ x.val)) (fun g k x ↦ Subtype.ext (ham g k x.val)) hinj u i
  exact (canonicalPowerRestrict_weightDescentOn hπ hs ha hover ht hw hw₀ hχ h v).symm

/-- Multiplying each coefficient by a scalar function has the same effect
as multiplying the reconstructed function by its pullback. -/
theorem powerDecompositionOn_symm_mul (v : canonicalPower E U 0)
    (s : (i : Fin (Nat.card G)) → canonicalPower E U (-(i.val : ℤ))) (x : openPreimage hπ U) :
    ((powerDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj U).symm
        (fun i ↦ ⟨v.val * (s i).val, by
          simpa using mul_mem_canonicalPower v.property (s i).property⟩)).val x =
      v.val (openProjection hπ U x) * ((powerDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj U).symm s).val x := by
  simp only [powerDecompositionOn_symm_apply, Pi.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

end ComplexGeometry
