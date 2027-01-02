module

public import ComplexGeometry.LineBundle.Projection.FrameDescent
public import ComplexGeometry.Manifold.SectionWeight.WeightExpansion
import ComplexGeometry.Manifold.Canonical.Section.PowerModule

/-!
# Character expansion in a frame of a pulled-back line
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

/-- Inverse powers account for the change from a function of weight `i`
to its coefficient downstairs. -/
def frameExpansion :
    (trivial E X).sections ≃ₗ[ℂ]
      ((i : Fin (Nat.card G)) → (L.power (-(i.val : ℤ))).sections) :=
  (LinearEquiv.ofEq (trivial E X).sections (canonicalPower E X 0) (by
    ext f
    rw [mem_trivial_sections_iff, mem_canonicalPower_zero_iff])).trans
    ((weightExpansion ha ha₁ ham hinj).trans (LinearEquiv.piCongrRight fun i ↦
      frameWeightDescent hπ v hv hover hχ hs ht (i.val : ℤ)))

theorem frameExpansion_symm_apply
    (u : (i : Fin (Nat.card G)) → (L.power (-(i.val : ℤ))).sections) (x : X) :
    ((frameExpansion hπ v hv hover hχ hs ht ha ha₁ ham hinj).symm u).val x =
      ∑ i, v.val x ^ (i.val : ℤ) * (u i).val (π x) := rfl

end ComplexGeometry.LineCocycle
