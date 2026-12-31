module

public import ComplexGeometry.LineBundle.Twist.Basic
public import ComplexGeometry.Manifold.Function.PowerDecomposition

/-!
# Changes of frame of the coefficients in the twisted decomposition

In each frame of the line bundle, apply the decomposition of holomorphic
functions. Along a fiber the change of frame is a single scalar, so it
commutes with extraction of a character coefficient.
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

variable (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) (hs : Surjective π)
  (ha : ∀ g, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (A g)) (hover : ∀ g, π ∘ A g = π)
  (ht : ∀ x y, π x = π y → ∃ g, A g x = y)
  (hw : w ∈ canonicalPower E X 1) (hw₀ : ∀ x, w x ≠ 0)
  (hχ : ∀ g, powerPullback E (A g) 1 w = (χ g : ℂ) • w)
  (ha₁ : ∀ x, A 1 x = x) (ham : ∀ g h x, A (g * h) x = A g (A h x)) (hinj : Injective χ)

/-- The coefficient of a section in one frame downstairs for one character. -/
def twistedCoeff (u : (L.pullback hπ.contMDiff).sections)
    (i : Fin (Nat.card G)) (j : ι) : canonicalPower E (L.domain j) (-(i.val : ℤ)) :=
  powerDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj (L.domain j)
    ((L.pullback hπ.contMDiff).sectionCoeff j u) i

theorem twistedCoeff_change (u : (L.pullback hπ.contMDiff).sections)
    (i : Fin (Nat.card G)) (j k : ι) (y : Y) (hj : y ∈ L.domain j) (hk : y ∈ L.domain k) :
    (L.twistedCoeff hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj u i k).val ⟨y, hk⟩ =
      L.factor j k y * (L.twistedCoeff hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj u i j).val ⟨y, hj⟩ := by
  obtain ⟨x, rfl⟩ := hs y
  let xj : openPreimage hπ (L.domain j) := ⟨x, hj⟩
  let xk : openPreimage hπ (L.domain k) := ⟨x, hk⟩
  have hf : (fun g ↦ ((L.pullback hπ.contMDiff).sectionCoeff k u).val
      (openDeck hπ hover (L.domain k) g xk)) =
      fun g ↦ L.factor j k (π x) * ((L.pullback hπ.contMDiff).sectionCoeff j u).val
        (openDeck hπ hover (L.domain j) g xj) := by
    funext g
    have hp : π (A g x) = π x := congrFun (hover g) x
    have hj' : π (A g x) ∈ L.domain j := hp.symm ▸ hj
    have hk' : π (A g x) ∈ L.domain k := hp.symm ▸ hk
    have he := (L.pullback hπ.contMDiff).coeff_change u.val hj' hk'
    change (L.pullback hπ.contMDiff).coeff u.val k (A g x) =
      L.factor j k (π (A g x)) * (L.pullback hπ.contMDiff).coeff u.val j (A g x) at he
    rw [hp] at he
    exact he
  have hc := congrFun (map_smul (characterExpansion hinj) (L.factor j k (π x))
    (fun g ↦ ((L.pullback hπ.contMDiff).sectionCoeff j u).val
      (openDeck hπ hover (L.domain j) g xj))) i
  have hc' : characterExpansion hinj
      (fun g ↦ ((L.pullback hπ.contMDiff).sectionCoeff k u).val
        (openDeck hπ hover (L.domain k) g xk)) i =
      L.factor j k (π x) * characterExpansion hinj
        (fun g ↦ ((L.pullback hπ.contMDiff).sectionCoeff j u).val
          (openDeck hπ hover (L.domain j) g xj)) i := by
    rw [hf]
    exact hc
  have hjac : mapJacobian E π x (π x) x ^ (-(i.val : ℤ)) ≠ 0 :=
    zpow_ne_zero _ (mapJacobian_ne_zero (hπ x) (mem_chart_source E x) (mem_chart_source E (π x)))
  have hjformula := powerDecompositionOn_apply hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj
    ((L.pullback hπ.contMDiff).sectionCoeff j u) i xj
  have hkformula := powerDecompositionOn_apply hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj
    ((L.pullback hπ.contMDiff).sectionCoeff k u) i xk
  apply mul_left_cancel₀ hjac
  change mapJacobian E π x (π x) x ^ (-(i.val : ℤ)) *
      (L.twistedCoeff hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj u i j).val ⟨π x, hj⟩ = _ at hjformula
  change mapJacobian E π x (π x) x ^ (-(i.val : ℤ)) *
      (L.twistedCoeff hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj u i k).val ⟨π x, hk⟩ = _ at hkformula
  rw [hkformula, hc']
  calc
    _ = L.factor j k (π x) * (characterExpansion hinj
        (fun g ↦ ((L.pullback hπ.contMDiff).sectionCoeff j u).val
          (openDeck hπ hover (L.domain j) g xj)) i * w xj.val ^ (-(i.val : ℤ))) := by
            dsimp [xj, xk]
            ring
    _ = _ := by rw [← hjformula]; ring

theorem existsUnique_twistedCoeff (u : (L.pullback hπ.contMDiff).sections)
    (i : Fin (Nat.card G)) :
    ∃! t : (L.twist (-(i.val : ℤ))).sections,
      ∀ j, L.twistCoeff (-(i.val : ℤ)) j t = L.twistedCoeff hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj u i j := by
  exact L.existsUnique_twist
    (fun j ↦ L.twistedCoeff hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj u i j)
    (fun j k y hj hk ↦ L.twistedCoeff_change hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj u i j k y hj hk)

end ComplexGeometry.LineCocycle
