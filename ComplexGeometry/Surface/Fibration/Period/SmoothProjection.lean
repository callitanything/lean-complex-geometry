module

public import ComplexGeometry.Surface.Fibration.Period.ChangeOfBase
public import ComplexGeometry.Manifold.Covering.Lift.HolomorphicLift
public import ComplexGeometry.Manifold.Covering.Lift.LiftAtlas
public import ComplexGeometry.Manifold.Covering.FiniteCover

/-!
# Smoothness of the base projection after an unramified change of base
-/

@[expose] public noncomputable section

open Function Set Filter
open scoped Topology

namespace ComplexGeometry

open scoped ContDiff Manifold

theorem FiberMotion.connectedSpace {X B F : Type} [TopologicalSpace X]
    [TopologicalSpace F] [ConnectedSpace F] {p : X → B} {u : ℂ → B}
    (T : FiberMotion p u F) (hu : Surjective u) : ConnectedSpace X := by
  have hs : Surjective T.toContinuousMap := by
    intro x
    obtain ⟨z,hz⟩ := hu (p x)
    obtain ⟨w,hw⟩ := (T.iso z).surjective (⟨x,hz.symm⟩ : ↥(p ⁻¹' {u z}))
    exact ⟨(z,w),congrArg Subtype.val hw⟩
  exact hs.connectedSpace T.toContinuousMap.continuous

namespace FiberSquare

variable {E X B C : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [TopologicalSpace C] [ChartedSpace ℂ C]
  {p : X → B} {q : C → B}

theorem base_submersion [ChartedSpace E (FiberSquare p q)]
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
    (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hq : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ q)
    (ht : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (total p q)) :
    ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (base p q) ∧
    ∀ y, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (base p q) y) := by
  have hb : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (base p q) :=
    contMDiff_of_lift_models hq (base p q).continuous
      (by rw [commutes]; exact hp.comp ht.contMDiff)
  refine ⟨hb,fun y w ↦ ?_⟩
  obtain ⟨x,hx⟩ := hd (total p q y) (mfderiv 𝓘(ℂ) 𝓘(ℂ) q (base p q y) w)
  obtain ⟨v,hv⟩ := ((ht y).mfderivToContinuousLinearEquiv (by simp)).surjective x
  refine ⟨v,((hq (base p q y)).mfderivToContinuousLinearEquiv (by simp)).injective ?_⟩
  let diff : (FiberSquare p q → B) → (E →L[ℂ] ℂ) :=
    fun k ↦ mfderiv 𝓘(ℂ,E) 𝓘(ℂ) k y
  have he := congrArg diff (commutes p q)
  dsimp only [diff] at he
  rw [mfderiv_comp y (hq.contMDiff.mdifferentiable (by simp) _)
      (hb.mdifferentiable (by simp) _),
    mfderiv_comp y (hp.mdifferentiable (by simp) _)
      (ht.contMDiff.mdifferentiable (by simp) _)] at he
  exact (DFunLike.congr_fun he v).trans
    ((congrArg (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p (total p q y)) hv).trans hx)

end FiberSquare

end ComplexGeometry
