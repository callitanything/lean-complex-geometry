module

public import ComplexGeometry.Manifold.Flow.Local.HolomorphicTrajectory
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The trajectory equation in local holomorphic coordinates
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {V : X → E} {γ η : ℂ → X} {z : ℂ}

/-- The differential equation at a single time. A solution on an open
set satisfies this condition at every point of the set. -/
structure IsTrajectoryAt (V : X → E) (γ : ℂ → X) (z : ℂ) : Prop where
  holomorphic : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ γ z
  velocity : modelDifferential ℂ E γ z 1 = V (γ z)

theorem isHolomorphicTrajectory_iff_forall :
    IsHolomorphicTrajectory V γ ↔ ∀ z, IsTrajectoryAt V γ z :=
  ⟨fun h z ↦ ⟨h.holomorphic z,h.velocity z⟩,
   fun h ↦ ⟨fun z ↦ (h z).holomorphic,fun z ↦ (h z).velocity⟩⟩

theorem IsTrajectoryAt.congr (h : IsTrajectoryAt V γ z) (he : η =ᶠ[𝓝 z] γ) :
    IsTrajectoryAt V η z := by
  refine ⟨h.holomorphic.congr_of_eventuallyEq he,?_⟩
  rw [he.eq_of_nhds,← h.velocity]
  exact DFunLike.congr_fun (he.mfderiv_eq (I := 𝓘(ℂ)) (I' := 𝓘(ℂ,E))) (1 : ℂ)

theorem IsTrajectoryAt.translate {a : ℂ} (h : IsTrajectoryAt V γ (z + a)) :
    IsTrajectoryAt V (fun t ↦ γ (t + a)) z := by
  let f := fun t ↦ t + a
  have hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f z :=
    (contDiffAt_id.add contDiffAt_const).contMDiffAt
  refine ⟨h.holomorphic.comp z hf,?_⟩
  change modelDifferential ℂ E (γ ∘ f) z 1 = _
  unfold modelDifferential
  rw [mfderiv_comp z (h.holomorphic.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
  change modelDifferential ℂ E γ (z + a) (fderiv ℂ f z 1) = _
  rw [show fderiv ℂ f z 1 = 1 from ((hasDerivAt_id' z).add_const a).deriv,h.velocity]

theorem isTrajectoryAt_iff_coordinate_deriv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {φ : X → F}
    (hφ : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ φ (γ z))
    (hγ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ γ z) :
    IsTrajectoryAt V γ z ↔
      HasDerivAt (φ ∘ γ) (modelDifferential E F φ (γ z) (V (γ z))) z := by
  have he := mfderiv_comp z (hφ.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at he
  have hd : HasDerivAt (φ ∘ γ)
      (modelDifferential E F φ (γ z) (modelDifferential ℂ E γ z 1)) z := by
    have h := ((hφ.contMDiffAt.comp z hγ).contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have h' : fderiv ℂ (φ ∘ γ) z 1 =
        modelDifferential E F φ (γ z) (modelDifferential ℂ E γ z 1) :=
      DFunLike.congr_fun he (1 : ℂ)
    rw [← h']
    exact h.hasDerivAt
  refine ⟨fun h ↦ by rwa [h.velocity] at hd,fun h ↦ ⟨hγ,?_⟩⟩
  exact (hφ.mfderivToContinuousLinearEquiv (by simp)).injective (hd.unique h)

end ComplexGeometry
