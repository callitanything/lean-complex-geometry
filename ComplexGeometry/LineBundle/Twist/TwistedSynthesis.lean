module

public import ComplexGeometry.LineBundle.Twist.Basic
public import ComplexGeometry.Manifold.Function.PowerDecomposition

/-!
# Synthesis of sections on a cover with coefficients in a pulled-back line bundle

The sum is computed in the chosen fiber coordinate of the line bundle.
The Jacobian appears for the canonical powers, and the pullback of the
other line bundle simply uses the chosen coordinate downstairs.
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

/-- The finite sum of pulled-back sections paired with powers of a volume form. -/
def twistedSum (π : X → Y) (w : X → ℂ) {d : ℕ}
    (s : (i : Fin d) → (L.twist (-(i.val : ℤ))).sections) (x : X) : ℂ :=
  ∑ i : Fin d, mapJacobian E π x (π x) x ^ (-(i.val : ℤ)) * (s i).val (π x) * w x ^ i.val

variable (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) (hs : Surjective π)
  (ha : ∀ g, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (A g)) (hover : ∀ g, π ∘ A g = π)
  (ht : ∀ x y, π x = π y → ∃ g, A g x = y)
  (hw : w ∈ canonicalPower E X 1) (hw₀ : ∀ x, w x ≠ 0)
  (hχ : ∀ g, powerPullback E (A g) 1 w = (χ g : ℂ) • w)
  (ha₁ : ∀ x, A 1 x = x) (ham : ∀ g h x, A (g * h) x = A g (A h x)) (hinj : Injective χ)

theorem coeff_twistedSum (s : (i : Fin (Nat.card G)) → (L.twist (-(i.val : ℤ))).sections) (j : ι) :
    (L.pullback hπ.contMDiff).coeff (L.twistedSum π w s) j ∘ Subtype.val =
      ((powerDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj (L.domain j)).symm
        (fun i : Fin (Nat.card G) ↦ L.twistCoeff (-(i.val : ℤ)) j (s i))).val := by
  funext x
  rw [powerDecompositionOn_symm_apply]
  simp only [Function.comp_apply, coeff, pullback, twistedSum, Finset.mul_sum, twistCoeff_apply]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [openProjection]
  ring

include hs ha hover ht hw hw₀ hχ ha₁ ham hinj in
theorem twistedSum_mem (s : (i : Fin (Nat.card G)) → (L.twist (-(i.val : ℤ))).sections) :
    L.twistedSum π w s ∈ (L.pullback hπ.contMDiff).sections := by
  apply ((L.pullback hπ.contMDiff).mem_sections_iff_coeffOn).mpr
  intro j
  have he := coeff_twistedSum L hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj s j
  exact he.symm ▸ ((powerDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj (L.domain j)).symm
    (fun i ↦ L.twistCoeff (-(i.val : ℤ)) j (s i))).property

/-- Synthesis is linear over the complex numbers. -/
def twistedSynthesis :
    ((i : Fin (Nat.card G)) → (L.twist (-(i.val : ℤ))).sections) →ₗ[ℂ] (L.pullback hπ.contMDiff).sections where
  toFun s := ⟨_, L.twistedSum_mem hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj s⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    funext x
    simp only [twistedSum, Pi.add_apply, Submodule.coe_add]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  map_smul' := by
    intro c a
    apply Subtype.ext
    funext x
    simp only [twistedSum, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [RingHom.id_apply]
    ring

theorem sectionCoeff_twistedSynthesis (s : (i : Fin (Nat.card G)) → (L.twist (-(i.val : ℤ))).sections) (j : ι) :
    (L.pullback hπ.contMDiff).sectionCoeff j (L.twistedSynthesis hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj s) =
      (powerDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj (L.domain j)).symm
        (fun i : Fin (Nat.card G) ↦ L.twistCoeff (-(i.val : ℤ)) j (s i)) := by
  apply Subtype.ext
  exact coeff_twistedSum L hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj s j

theorem twistedSynthesis_injective :
    Injective (L.twistedSynthesis hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj) := by
  intro s t h
  funext i
  apply L.twistCoeff_ext
  intro j
  have hh := congrArg ((L.pullback hπ.contMDiff).sectionCoeff j) h
  rw [sectionCoeff_twistedSynthesis, sectionCoeff_twistedSynthesis] at hh
  have he := (powerDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj (L.domain j)).symm.injective hh
  exact congr_fun he i

end ComplexGeometry.LineCocycle
