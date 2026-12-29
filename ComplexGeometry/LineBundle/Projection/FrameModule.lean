module

public import ComplexGeometry.LineBundle.Projection.FrameOpen
public import ComplexGeometry.LineBundle.Sheaf.Basic

/-!
# Linearity and restriction of the coefficients in a frame
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory Opposite

variable {E G ι : Type*} {X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y]
  [Group G] {A : G → X → X} {χ : G →* ℂˣ} {π : X → Y}
  {L : LineCocycle E Y ι} (hπ : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ π)
  (v : (L.pullback hπ.contMDiff).sections) (hv : ∀ x, v.val x ≠ 0)
  (hover : ∀ g, π ∘ A g = π) (hχ : ∀ g x, v.val (A g x) = (χ g : ℂ) * v.val x)
variable (hs : Surjective π) (ht : ∀ x y, π x = π y → ∃ g, A g x = y)
variable [Finite G] (ha : ∀ g, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (A g)) (ha₁ : ∀ x, A 1 x = x)
  (ham : ∀ g h x, A (g * h) x = A g (A h x)) (hinj : Injective χ)

/-- The equivalence on an open is linear over the holomorphic functions there. -/
def frameDirectImageEquivOn (U : Opens Y) :
    ((holomorphicPushforward hπ.contMDiff).obj (trivial E X).moduleSheaf).val.obj (op U) ≃ₗ[
      (holomorphicStructureSheaf E Y).obj.obj (op U)]
      ((i : Fin (Nat.card G)) → (L.power (-(i.val : ℤ))).moduleSheaf.val.obj (op U)) where
  toFun := frameExpansionOn hπ v hv hover hχ hs ht ha ha₁ ham hinj U
  invFun := (frameExpansionOn hπ v hv hover hχ hs ht ha ha₁ ham hinj U).symm
  left_inv := by
    exact (frameExpansionOn hπ v hv hover hχ hs ht ha ha₁ ham hinj U).symm_apply_apply
  right_inv := by
    exact (frameExpansionOn hπ v hv hover hχ hs ht ha ha₁ ham hinj U).apply_symm_apply
  map_add' := by
    exact (frameExpansionOn hπ v hv hover hχ hs ht ha ha₁ ham hinj U).map_add
  map_smul' := by
    intro g u
    change HolomorphicFunction E U at g
    let (i : Fin (Nat.card G)) : Module (HolomorphicFunction E U) ((L.power (-(i.val : ℤ))).sectionsOn U) :=
      ((L.power (-(i.val : ℤ))).restrict U).sectionsModule
    let D := frameExpansionOn hπ v hv hover hχ hs ht ha ha₁ ham hinj U
    apply D.symm.injective
    have hmul : (g • D u) =
        (fun i ↦ ⟨fun z ↦ g z * (D u i).val z,
          ((L.power (-(i.val : ℤ))).restrict U).smul_mem_sections g (D u i)⟩) := by
      funext i
      apply Subtype.ext
      rfl
    erw [hmul, D.symm_apply_apply]
    apply Subtype.ext
    funext x
    have he := frameExpansionOn_symm_apply hπ v hv hover hχ hs ht ha ha₁ ham hinj
      (fun i ↦ ⟨fun z ↦ g z * (D u i).val z,
          ((L.power (-(i.val : ℤ))).restrict U).smul_mem_sections g (D u i)⟩) x
    erw [he]
    change g (openProjection hπ U x) * u.val x = _
    have hu := frameExpansionOn_symm_apply hπ v hv hover hχ hs ht ha ha₁ ham hinj (D u) x
    erw [D.symm_apply_apply] at hu
    rw [hu, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change g (openProjection hπ U x) *
      (v.val x.val ^ (i.val : ℤ) * (D u i).val (openProjection hπ U x)) = _
    ring

theorem frameDirectImageEquivOn_naturality {U V : (Opens (TopCat.of Y))ᵒᵖ} (f : U ⟶ V)
    (u : ((holomorphicPushforward hπ.contMDiff).obj (trivial E X).moduleSheaf).val.obj U)
    (i : Fin (Nat.card G)) :
    frameDirectImageEquivOn hπ v hv hover hχ hs ht ha ha₁ ham hinj (unop V)
        (((holomorphicPushforward hπ.contMDiff).obj (trivial E X).moduleSheaf).val.map f u) i =
      (L.power (-(i.val : ℤ))).moduleSheaf.val.map f
        (frameDirectImageEquivOn hπ v hv hover hχ hs ht ha ha₁ ham hinj (unop U) u i) := by
  let h : unop V ≤ unop U := f.unop.le
  let D := frameExpansionOn hπ v hv hover hχ hs ht ha ha₁ ham hinj
  let s : (i : Fin (Nat.card G)) → (L.power (-(i.val : ℤ))).sectionsOn (unop V) :=
    fun i ↦ (L.power (-(i.val : ℤ))).restrictSections h (D (unop U) u i)
  have he : D (unop V) ((trivial E X).restrictSections (openPreimage_mono hπ h) u) = s := by
    apply (D (unop V)).symm.injective
    erw [(D (unop V)).symm_apply_apply]
    apply Subtype.ext
    funext x
    have h₁ := frameExpansionOn_symm_apply hπ v hv hover hχ hs ht ha ha₁ ham hinj s x
    erw [h₁]
    have h₂ := frameExpansionOn_symm_apply hπ v hv hover hχ hs ht ha ha₁ ham hinj
      (D (unop U) u) (Opens.inclusion (openPreimage_mono hπ h) x)
    erw [(D (unop U)).symm_apply_apply] at h₂
    exact h₂
  exact congrFun he i

end ComplexGeometry.LineCocycle
