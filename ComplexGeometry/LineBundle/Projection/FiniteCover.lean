module

public import ComplexGeometry.LineBundle.Twist.TwistedCoefficients
public import ComplexGeometry.LineBundle.Twist.TwistedSynthesis

/-!
# Projection formula for sections on a finite cover with a volume character

The equivalence and both evaluation formulas are independent of compactness.
The index is the exponent of the character. Its contribution downstairs
has the opposite canonical exponent.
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

theorem twistedSynthesis_surjective :
    Surjective (L.twistedSynthesis hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj) := by
  classical
  intro u
  choose s h using fun i ↦ (L.existsUnique_twistedCoeff hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj u i).exists
  refine ⟨s, ?_⟩
  apply (L.pullback hπ.contMDiff).sectionCoeff_ext
  intro j
  rw [L.sectionCoeff_twistedSynthesis hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj]
  apply (powerDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj (L.domain j)).injective
  simp only [LinearEquiv.apply_symm_apply]
  funext i
  exact h i j

/-- Decompose the sections of a pullback as a finite family of twisted sections. -/
def twistedDecomposition :
    (L.pullback hπ.contMDiff).sections ≃ₗ[ℂ] ((i : Fin (Nat.card G)) → (L.twist (-(i.val : ℤ))).sections) :=
  (LinearEquiv.ofBijective (L.twistedSynthesis hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj)
    ⟨L.twistedSynthesis_injective hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj,
      L.twistedSynthesis_surjective hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj⟩).symm

theorem twistCoeff_twistedDecomposition (u : (L.pullback hπ.contMDiff).sections)
    (i : Fin (Nat.card G)) (j : ι) :
    L.twistCoeff (-(i.val : ℤ)) j (L.twistedDecomposition hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj u i) =
      L.twistedCoeff hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj u i j := by
  have he := (L.twistedDecomposition hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj).symm_apply_apply u
  have hh := congrArg ((L.pullback hπ.contMDiff).sectionCoeff j) he
  change (L.pullback hπ.contMDiff).sectionCoeff j
    (L.twistedSynthesis hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj
      (L.twistedDecomposition hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj u)) = _ at hh
  rw [L.sectionCoeff_twistedSynthesis hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj] at hh
  have hh' := congrArg (powerDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj (L.domain j)) hh
  have hi := congrFun hh' i
  simpa [twistedCoeff] using hi

theorem twistedDecomposition_apply (u : (L.pullback hπ.contMDiff).sections)
    (i : Fin (Nat.card G)) (x : X) :
    mapJacobian E π x (π x) x ^ (-(i.val : ℤ)) *
        (L.twistedDecomposition hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj u i).val (π x) =
      characterExpansion hinj (fun g ↦ u.val (A g x)) i * w x ^ (-(i.val : ℤ)) := by
  let j := L.indexAt (π x)
  let z : openPreimage hπ (L.domain j) := ⟨x, L.mem_domain (π x)⟩
  have hh := powerDecompositionOn_apply hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj
    ((L.pullback hπ.contMDiff).sectionCoeff j u) i z
  have hc := congrFun (congrArg Subtype.val
    (L.twistCoeff_twistedDecomposition hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj u i j))
    ⟨π x, L.mem_domain (π x)⟩
  have hval : (L.twistedCoeff hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj u i j).val
      ⟨π x, L.mem_domain (π x)⟩ =
      (L.twistedDecomposition hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj u i).val (π x) := by
    simpa [j] using hc.symm
  have hf : (fun g ↦ ((L.pullback hπ.contMDiff).sectionCoeff j u).val
      (openDeck hπ hover (L.domain j) g z)) = fun g ↦ u.val (A g x) := by
    funext g
    have hp : π (A g x) = π x := congrFun (hover g) x
    change L.factor (L.indexAt (π (A g x))) j (π (A g x)) * u.val (A g x) = _
    rw [hp]
    simp [j, L.self _ _ (L.mem_domain (π x))]
  change mapJacobian E π x (π x) x ^ (-(i.val : ℤ)) *
    (L.twistedCoeff hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj u i j).val
      ⟨π x, L.mem_domain (π x)⟩ = _ at hh
  rw [hval, hf] at hh
  exact hh

theorem twistedDecomposition_symm_apply (s : (i : Fin (Nat.card G)) → (L.twist (-(i.val : ℤ))).sections) (x : X) :
    ((L.twistedDecomposition hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj).symm s).val x =
      ∑ i : Fin (Nat.card G), mapJacobian E π x (π x) x ^ (-(i.val : ℤ)) *
        (s i).val (π x) * w x ^ i.val := by
  change L.twistedSum π w s x = _
  rfl

end ComplexGeometry.LineCocycle
