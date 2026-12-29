module

public import ComplexGeometry.Manifold.DifferentialOperator.Index.RealWeight
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Complexification
public import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification.Index

/-!
# Solvability of a Laplace type operator with trivial kernel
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

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]

open Function
local notation "S" => Cₛ^∞⟮I₀; F, V⟯

/-- Surjectivity on smooth real sections follows from injectivity if the second order
symbol is a positive scalar multiple of the symbol of the Hodge Laplacian. -/
theorem laplace_solvable {P : S →ₗ[ℝ] S}
    (hP : P ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ S S 2)
    {c : ℝ} (h : IsSectionLaplaceType
      (⟨P,hP⟩ : differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ S S 2) c)
    (hinj : Injective P) : Surjective P := by
  classical
  have hc := complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators (D:=P) (k:=2) (M:=M) (n:=n) hP
  rw [Nat.cast_ofNat] at hc
  let : Nontrivial (Complexification F) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by simp [Module.finrank_pos])
  have he : IsSectionClassicalElliptic 2 (complexifyLinearMap P) :=
    h.isSectionClassicalElliptic_complexifyLinearMap
  have hidx : (complexifyLinearMap P).index = 0 := by
    refine smooth_index_zero_of_smul
      (a:=fun x (ξ : TangentSpace I₀ x →L[ℝ] ℝ) ↦ ((c * ‖ξ‖ ^ 2 : ℝ) : ℂ))
      hc h.sectionClassicalPrincipalSymbol_complexifyLinearMap ?_
    intro x ξ hξ
    exact Complex.ofReal_mem_slitPlane.2 (mul_pos h.pos (sq_pos_of_ne_zero
      (fun heq ↦ hξ ((ContinuousLinearMap.opNorm_zero_iff ξ).1 heq))))
  have hj : Injective (complexifyLinearMap P) := by
    rw [complexifyLinearMap_eq_arrowCongr]
    apply (complexificationEquiv I₀ F ∞ V).injective.comp
    exact ((LinearMap.baseChange_injective_iff (A:=ℂ) (f:=P)).mpr hinj).comp
      (complexificationEquiv I₀ F ∞ V).symm.injective
  have hs : Surjective (complexifyLinearMap P) := by
    have := he.finiteDimensional_coker hc
    apply LinearMap.surjective_of_index_eq_finrank_ker
    rw [hidx,LinearMap.ker_eq_bot.mpr hj]
    simp
  rw [complexifyLinearMap_eq_arrowCongr] at hs
  apply (LinearMap.baseChange_surjective_iff (A:=ℂ) (f:=P)).mp
  intro s
  obtain ⟨y,hy⟩ := hs (complexificationEquiv I₀ F ∞ V s)
  exact ⟨(complexificationEquiv I₀ F ∞ V).symm y,(complexificationEquiv I₀ F ∞ V).injective hy⟩

end ComplexGeometry.SurfaceAnalysis
