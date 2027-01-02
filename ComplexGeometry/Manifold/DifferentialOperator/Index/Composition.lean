module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Prod
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Kernel estimates for a composite and diagonal commutators
-/

@[expose] public noncomputable section

open TauCeti Function
namespace ComplexGeometry.SurfaceAnalysis

set_option Elab.async false
set_option maxHeartbeats 1000000

section Algebra
variable {A U W : Type*} [CommSemiring A] [Algebra ℝ A]
  [AddCommGroup U] [Module A U] [Module ℝ U] [IsScalarTower ℝ A U]
  [AddCommGroup W] [Module A W] [Module ℝ W] [IsScalarTower ℝ A W]

omit [Module A U] [IsScalarTower ℝ A U] [Module A W] [IsScalarTower ℝ A W] in
/-- If the composite satisfies the Fredholm alternative at zero, an injection
into a strict subspace forces a nonzero vector in the kernel of the second map. -/
theorem kernel_from_composite (D : U →ₗ[ℝ] W) (P : W × W →ₗ[ℝ] U × U)
    (h₁ : Injective D) (h₂ : ¬Surjective D)
    (h : Injective (P ∘ₗ D.prodMap D) → Surjective (P ∘ₗ D.prodMap D)) :
    ∃ w, w ≠ 0 ∧ P w = 0 := by
  by_contra! hker
  have hi : Injective P := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact fun w hw ↦ by_contra fun hn ↦ hker w hn hw
  have hs := h (hi.comp (show Injective (D.prodMap D) from
    fun x y hxy ↦ Prod.ext (h₁ (congrArg Prod.fst hxy)) (h₁ (congrArg Prod.snd hxy))))
  apply h₂
  intro v
  obtain ⟨z,hz⟩ := hs (P (v,0))
  exact ⟨z.1,congrArg Prod.fst (hi hz)⟩

theorem comm_diag (D : U →ₗ[ℝ] W) (f : A) :
    smulCommutator ℝ f (D.prodMap D) =
      (smulCommutator ℝ f D).prodMap (smulCommutator ℝ f D) := by
  apply LinearMap.ext
  intro p
  simp only [smulCommutator_apply_apply,LinearMap.prodMap_apply,Prod.smul_fst,Prod.smul_snd]
  rfl

/-- A zero order perturbation of the adjoint gives no second order terms. -/
theorem comm_comp_pair (D : U →ₗ[ℝ] W) (Q : W →ₗ[ℝ] U) (P : W × W →ₗ[ℝ] U × U)
    (hD : D ∈ differentialOperators ℝ A U W 1)
    (hP : ∀ f : A, smulCommutator ℝ f P = smulCommutator ℝ f (Q.prodMap Q))
    (f g : A) :
    smulCommutator ℝ g (smulCommutator ℝ f (P ∘ₗ D.prodMap D)) =
      let T := smulCommutator ℝ g (smulCommutator ℝ f (Q ∘ₗ D))
      T.prodMap T := by
  have h0 : smulCommutator ℝ g (smulCommutator ℝ f D) = 0 :=
    mem_differentialOperators_zero_iff_smulCommutator.mp
      (mem_differentialOperators_succ_iff.mp hD f) g
  dsimp only
  rw [← comm_diag,← comm_diag,
    show (Q ∘ₗ D).prodMap (Q ∘ₗ D) = Q.prodMap Q ∘ₗ D.prodMap D by rfl]
  have h2 : smulCommutator ℝ g (smulCommutator ℝ f (D.prodMap D)) = 0 := by
    rw [comm_diag,comm_diag,h0]
    rfl
  simp only [smulCommutator_comp,map_add,h2,hP,LinearMap.comp_zero,zero_add]

end Algebra
end ComplexGeometry.SurfaceAnalysis
