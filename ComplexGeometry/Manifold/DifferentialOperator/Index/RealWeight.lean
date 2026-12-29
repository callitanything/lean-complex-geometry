module

public import ComplexGeometry.Manifold.DifferentialOperator.Index.ScalarSymbol
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Complexification
public import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification.Index

/-!
# Negative scalar symbols on a real vector bundle
-/

@[expose] public noncomputable section

open Bundle TauCeti MeasureTheory ContMDiffSection
open scoped ContDiff Manifold TensorProduct RealInnerProductSpace TauCeti.Complexification
namespace ComplexGeometry.SurfaceAnalysis

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 512

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)
local notation "Smooth" => Cₛ^∞⟮I₀; ℝ, Bundle.Trivial M ℝ⟯

/-- The real principal symbol has the opposite sign from the classical order-two symbol. -/
theorem real_weight_index_zero
    {P : Smooth →ₗ[ℝ] Smooth}
    (hD : P ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Smooth Smooth 2)
    (a : (x : M) → (TangentSpace I₀ x →L[ℝ] ℝ) → ℝ)
    (ha : ∀ x ξ, ξ ≠ 0 → 0 < a x ξ)
    (hs : ∀ x ξ, sectionPrincipalSymbol I₀ (x:=x) BoundarylessManifold.isInteriorPoint
      (⟨P,hD⟩ : differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Smooth Smooth 2) ξ =
        (-a x ξ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) : P.index = 0 := by
  classical
  have hc := complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators (D:=P) (k:=2) (M:=M) (n:=n) hD
  rw [Nat.cast_ofNat] at hc
  rw [← index_complexifyLinearMap P]
  let b (x : M) (ξ : TangentSpace I₀ x →L[ℝ] ℝ) : ℂ := if ξ = 0 then 0 else a x ξ
  let : Nontrivial (Complexification ℝ) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by simp)
  refine smooth_index_zero_of_smul (a:=b) hc ?_ ?_
  · intro x ξ
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp [b,sectionClassicalPrincipalSymbol_zero_covector]
    have hsymb := TauCeti.sectionClassicalPrincipalSymbol_complexifyLinearMap (D:=P) (k:=2) hD x hξ
    rw [Nat.cast_ofNat] at hsymb
    rw [hsymb,hs,LinearMap.baseChange_smul,LinearMap.baseChange_id]
    refine LinearMap.ext fun v ↦ ?_
    simp only [b,ite_eq_right hξ,LinearMap.smul_apply,LinearMap.id_apply,Complex.I_sq]
    module
  · intro x ξ hξ
    simpa only [b,ite_eq_right hξ] using Complex.ofReal_mem_slitPlane.2 (ha x ξ hξ)

end ComplexGeometry.SurfaceAnalysis
