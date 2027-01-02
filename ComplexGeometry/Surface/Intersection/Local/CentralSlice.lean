module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import ComplexGeometry.Manifold.Covering.Lift.LocalLift

/-!
# Setting the second local coordinate equal to zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {x : M} {z w : M → ℂ}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem exists_central_slice (hq : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ (fun y ↦ (z y,w y)) x)
    (hz : z x = 0) (hw : w x = 0) :
    ∃ γ : ℂ → M, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ γ 0 ∧ γ 0 = x ∧
      z ∘ γ =ᶠ[𝓝 0] id ∧ (∀ᶠ r in 𝓝 (0 : ℂ), w (γ r) = 0) ∧
      ∀ᶠ y in 𝓝 x, w y = 0 → γ (z y) = y := by
  let j (r : ℂ) := (r,(0 : ℂ))
  have hj : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ j 0 := contMDiffAt_id.prodMk_space contMDiffAt_const
  have h₀ : (z x,w x) = j 0 := Prod.ext hz hw
  have hh := hq.contMDiffAt_localInverse
  have hr := hq.localInverse_eventuallyEq_right
  simp only [h₀] at hh hr
  have he : ∀ᶠ r in 𝓝 (0 : ℂ), (z (hq.localInverse (j r)),w (hq.localInverse (j r))) = j r :=
    hj.continuousAt.eventually hr
  refine ⟨hq.localInverse ∘ j,hh.comp _ hj,?_,he.mono fun _ h ↦ congrArg Prod.fst h,
    he.mono fun _ h ↦ congrArg Prod.snd h,?_⟩
  · rw [comp_apply,← h₀]
    exact hq.localInverse_eventuallyEq_left.eq_of_nhds
  · filter_upwards [hq.localInverse_eventuallyEq_left] with y hy hy'
    change hq.localInverse (z y,0) = y
    rw [← hy']
    exact hy

end ComplexGeometry
