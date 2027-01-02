module

public import ComplexGeometry.LineBundle.Projection.FrameWeight
import ComplexGeometry.LineBundle.Pullback.Descent
import ComplexGeometry.LineBundle.Tensor.Local

/-!
# Descent after removing the weight of a line frame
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

include hs ht in
theorem surjective_toFrameWeight (i : ℤ) :
    Surjective (toFrameWeight hπ v hv hover hχ i) := by
  intro f
  obtain ⟨hf,hw⟩ := mem_weightFunctions_iff.mp f.property
  let t : ((L.power (-i)).pullback hπ.contMDiff).sections := ⟨v.val ^ (-i) * f.val, by
    rw [pullback_power]
    have h := (L.pullback hπ.contMDiff).mul_mem_power
      ((L.pullback hπ.contMDiff).zpow_mem_power v.property hv (-i))
      ((L.pullback hπ.contMDiff).power_zero_mem_iff.mpr hf)
    simpa only [add_zero] using h⟩
  have hi : ∀ x y, π x = π y → t.val x = t.val y := by
    intro x y hxy
    obtain ⟨g,rfl⟩ := ht x y hxy
    change v.val x ^ (-i) * f.val x = v.val (A g x) ^ (-i) * f.val (A g x)
    rw [hχ, hw, mul_zpow, zpow_neg (χ g : ℂ)]
    have hn := zpow_ne_zero i (Units.ne_zero (χ g))
    field_simp
  obtain ⟨u,hu,_⟩ := ((L.power (-i)).existsUnique_descent hπ hs t).mpr hi
  refine ⟨u,Subtype.ext (funext fun x ↦ ?_)⟩
  have he : u.val (π x) = v.val x ^ (-i) * f.val x := congrFun (congrArg Subtype.val hu) x
  rw [toFrameWeight_apply, he, zpow_neg, mul_inv_cancel_left₀ (zpow_ne_zero i (hv x))]

/-- In the target the sign of the exponent is opposite to the weight. -/
def frameWeightDescent (i : ℤ) : weightFunctions E A χ i ≃ₗ[ℂ] (L.power (-i)).sections :=
  (LinearEquiv.ofBijective (toFrameWeight hπ v hv hover hχ i)
    ⟨injective_toFrameWeight hπ v hv hover hχ hs i,
      surjective_toFrameWeight hπ v hv hover hχ hs ht i⟩).symm

theorem frameWeightDescent_symm_apply {i : ℤ} (t : (L.power (-i)).sections) (x : X) :
    ((frameWeightDescent hπ v hv hover hχ hs ht i).symm t).val x =
      v.val x ^ i * t.val (π x) := rfl

end ComplexGeometry.LineCocycle
