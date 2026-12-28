module

public import ComplexGeometry.LineBundle.Projection.ProjectionOpen
public import ComplexGeometry.LineBundle.Sheaf.Basic

/-!
# The local projection formula as a module equivalence

Sections upstairs carry the action of holomorphic functions on the
base by restriction of scalars. The components downstairs are the same
coefficients as in the decomposition of twisted sections.
-/

@[expose] public noncomputable section

open Function CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace ComplexGeometry.LineCocycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X Y : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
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

/-- The equivalence on an open is linear over the holomorphic functions there. -/
def twistedDirectImageEquivOn (U : Opens Y) :
    ((holomorphicPushforward hπ.contMDiff).obj (L.pullback hπ.contMDiff).moduleSheaf).val.obj (op U) ≃ₗ[
      (holomorphicStructureSheaf E Y).obj.obj (op U)]
      ((i : Fin (Nat.card G)) → (L.twist (-(i.val : ℤ))).moduleSheaf.val.obj (op U)) where
  toFun := L.twistedDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj U
  invFun := (L.twistedDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj U).symm
  left_inv := by
    exact (L.twistedDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj U).symm_apply_apply
  right_inv := by
    exact (L.twistedDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj U).apply_symm_apply
  map_add' := by
    exact (L.twistedDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj U).map_add
  map_smul' := by
    intro g u
    change HolomorphicFunction E U at g
    let (i : Fin (Nat.card G)) : Module (HolomorphicFunction E U) ((L.twist (-(i.val : ℤ))).sectionsOn U) :=
      ((L.twist (-(i.val : ℤ))).restrict U).sectionsModule
    let D := L.twistedDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj U
    apply D.symm.injective
    have hmul : (g • D u) =
        (fun i ↦ ⟨fun z ↦ g z * (D u i).val z,
          ((L.twist (-(i.val : ℤ))).restrict U).smul_mem_sections g (D u i)⟩) := by
      funext i
      apply Subtype.ext
      rfl
    erw [hmul, D.symm_apply_apply]
    apply Subtype.ext
    funext x
    have he := L.twistedDecompositionOn_symm_apply hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj
      (fun i ↦ ⟨fun z ↦ g z * (D u i).val z,
          ((L.twist (-(i.val : ℤ))).restrict U).smul_mem_sections g (D u i)⟩) x
    erw [he]
    change g (openProjection hπ U x) * u.val x = _
    have hu := L.twistedDecompositionOn_symm_apply hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj (D u) x
    erw [D.symm_apply_apply] at hu
    rw [hu, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change g (openProjection hπ U x) *
      (mapJacobian E π x.val (π x.val) x.val ^ (-(i.val : ℤ)) *
        (D u i).val (openProjection hπ U x) * w x.val ^ i.val) = _
    ring

theorem twistedDirectImageEquivOn_naturality {U V : (Opens (TopCat.of Y))ᵒᵖ} (f : U ⟶ V)
    (u : ((holomorphicPushforward hπ.contMDiff).obj (L.pullback hπ.contMDiff).moduleSheaf).val.obj U)
    (i : Fin (Nat.card G)) :
    L.twistedDirectImageEquivOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj (unop V)
        (((holomorphicPushforward hπ.contMDiff).obj (L.pullback hπ.contMDiff).moduleSheaf).val.map f u) i =
      (L.twist (-(i.val : ℤ))).moduleSheaf.val.map f
        (L.twistedDirectImageEquivOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj (unop U) u i) := by
  let h : unop V ≤ unop U := f.unop.le
  let D := L.twistedDecompositionOn hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj
  let s : (i : Fin (Nat.card G)) → (L.twist (-(i.val : ℤ))).sectionsOn (unop V) :=
    fun i ↦ (L.twist (-(i.val : ℤ))).restrictSections h (D (unop U) u i)
  have he : D (unop V) ((L.pullback hπ.contMDiff).restrictSections (openPreimage_mono hπ h) u) = s := by
    apply (D (unop V)).symm.injective
    erw [(D (unop V)).symm_apply_apply]
    apply Subtype.ext
    funext x
    have h₁ := L.twistedDecompositionOn_symm_apply hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj s x
    erw [h₁]
    have h₂ := L.twistedDecompositionOn_symm_apply hπ hs ha hover ht hw hw₀ hχ ha₁ ham hinj
      (D (unop U) u) (Opens.inclusion (openPreimage_mono hπ h) x)
    erw [(D (unop U)).symm_apply_apply] at h₂
    exact h₂
  exact congrFun he i

end ComplexGeometry.LineCocycle
