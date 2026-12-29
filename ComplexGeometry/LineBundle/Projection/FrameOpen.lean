module

public import ComplexGeometry.LineBundle.Projection.FrameExpansion
public import ComplexGeometry.Manifold.SectionWeight.WeightRestriction
public import ComplexGeometry.LineBundle.Section.Restriction

/-!
# Frame expansion over every open set of the base
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E X Y G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y]
  [Group G] {A : G → X → X} {χ : G →* ℂˣ} {π : X → Y}
  {L : LineCocycle E Y ι} (hπ : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ π)
  (v : (L.pullback hπ.contMDiff).sections) (hv : ∀ x, v.val x ≠ 0)
  (hover : ∀ g, π ∘ A g = π) (hχ : ∀ g x, v.val (A g x) = (χ g : ℂ) * v.val x)
variable (hs : Surjective π) (ht : ∀ x y, π x = π y → ∃ g, A g x = y)
variable [Finite G] (ha : ∀ g, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (A g)) (ha₁ : ∀ x, A 1 x = x)
  (ham : ∀ g h x, A (g * h) x = A g (A h x)) (hinj : Injective χ)

/-- Restrict the frame without changing its coefficients. -/
def frameExpansionOn (U : Opens Y) :
    (trivial E X).sectionsOn (openPreimage hπ U) ≃ₗ[ℂ]
      ((i : Fin (Nat.card G)) → (L.power (-(i.val : ℤ))).sectionsOn U) :=
  frameExpansion (L := L.restrict U) (χ := χ) (isLocalDiffeomorph_openProjection hπ U)
    ((L.pullback hπ.contMDiff).toOpen (openPreimage hπ U) v)
    (fun x ↦ hv x.val) (openProjection_comp_openDeck hπ hover U)
    (fun g x ↦ hχ g x.val) (surjective_openProjection hπ hs U)
    (openDeck_transitive hπ hover ht U) (contMDiff_openDeck hπ hover ha U)
    (fun x ↦ Subtype.ext (ha₁ x.val)) (fun g k x ↦ Subtype.ext (ham g k x.val)) hinj

theorem frameExpansionOn_symm_apply {U : Opens Y}
    (u : (i : Fin (Nat.card G)) → (L.power (-(i.val : ℤ))).sectionsOn U)
    (x : openPreimage hπ U) :
    ((frameExpansionOn hπ v hv hover hχ hs ht ha ha₁ ham hinj U).symm u).val x =
      ∑ i, v.val x.val ^ (i.val : ℤ) * (u i).val (openProjection hπ U x) := rfl

end ComplexGeometry.LineCocycle
