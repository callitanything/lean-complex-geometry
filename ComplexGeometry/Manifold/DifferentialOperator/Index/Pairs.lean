module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Geometry.Manifold.DerivationBundle
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.RingTheory.Derivation.DifferentialOperator
public import TauCeti.Topology.Algebra.Module.Complexification
import ComplexGeometry.Manifold.DifferentialOperator.Index.Laplace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Prod

/-!
# The Fredholm alternative for pairs of sections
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
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] (V x × V x))] [∀ x, IsComplexificationTopology (V x × V x)]

open Function
open scoped Bundle
local notation "S" => Cₛ^∞⟮I₀; F, V⟯

local notation "SS" => Cₛ^∞⟮I₀; F × F, V ×ᵇ V⟯
local notation "R₀" => C^∞⟮I₀, M; ℝ⟯

theorem laplace_pairs (L : S →ₗ[ℝ] S) (T : S × S →ₗ[ℝ] S × S)
    (hL : ∀ (f g : R₀) (s : S) (x : M),
      smulCommutator ℝ g (smulCommutator ℝ f L) s x =
        -(2 * ⟪Manifold.mgradient I₀ f x, Manifold.mgradient I₀ g x⟫) • s x)
    (hT : ∀ f g : R₀, smulCommutator ℝ g (smulCommutator ℝ f T) =
      let U := smulCommutator ℝ g (smulCommutator ℝ f L)
      U.prodMap U)
    (hi : Injective T) : Surjective T := by
  let e : SS ≃ₗ[ℝ] S × S := ContMDiffSection.prodLinearEquiv ℝ I₀ F F ∞ V V
  let P := e.symm.toLinearMap ∘ₗ T ∘ₗ e.toLinearMap
  have he (f : R₀) (s : SS) : e (f • s) = f • e s := by
    apply Prod.ext <;> apply ContMDiffSection.ext <;> intro x <;> simp [e]
  have hP (f g : R₀) (s : SS) (x : M) :
      smulCommutator ℝ g (smulCommutator ℝ f P) s x =
        -(2 * ⟪Manifold.mgradient I₀ f x, Manifold.mgradient I₀ g x⟫) • s x := by
    have hk : e (smulCommutator ℝ g (smulCommutator ℝ f P) s) =
        smulCommutator ℝ g (smulCommutator ℝ f T) (e s) := by
      simp only [smulCommutator_apply_apply,P,map_sub,he,LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply]
    rw [hT] at hk
    apply Prod.ext
    · have h := congrArg (fun z : S × S ↦ z.1 x) hk
      simpa [e] using h.trans (hL f g (e s).1 x)
    · have h := congrArg (fun z : S × S ↦ z.2 x) hk
      simpa [e] using h.trans (hL f g (e s).2 x)
  have hs := laplace_solvable
    (mem_differentialOperators_two_of_smulCommutator_smulCommutator hP)
    (isSectionLaplaceType_of_smulCommutator_smulCommutator hP)
    (e.symm.injective.comp (hi.comp e.injective))
  intro a
  obtain ⟨s,hs⟩ := hs (e.symm a)
  exact ⟨e s,e.symm.injective hs⟩

end ComplexGeometry.SurfaceAnalysis
