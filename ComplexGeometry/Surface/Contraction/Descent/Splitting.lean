module

public import ComplexGeometry.Surface.Exceptional.ExceptionalDegree
public import Mathlib.LinearAlgebra.Prod
import ComplexGeometry.Surface.Contraction.Descent.Homology

/-!
# Integral splitting by the projection and the exceptional degree

The second coordinate is minus the degree, so the exceptional class
is the positive generator of the new copy of the integers.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

open PointBlowup

open CategoryTheory Limits AlgebraicTopology

universe u v w

namespace Contraction

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {i : RiemannSphere → X}
  {e : E ≃L[ℂ] ℂ × ℂ} (D : Contraction e i)

variable [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  [ParacompactSpace X] [SecondCountableTopology X]

attribute [local instance high] Prod.instModule

theorem bijective_map_prod :
    Bijective ((IntegralHomology.map D.projection 2).prod (-D.exceptionalDegree)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h₁ : IntegralHomology.map D.projection 2 x = 0 := congrArg Prod.fst hx
    have h₂ : -D.exceptionalDegree x = 0 := congrArg Prod.snd hx
    obtain ⟨k,rfl⟩ := D.map_two_eq_zero_iff.mp h₁
    rw [map_zsmul,D.exceptionalDegree_class] at h₂
    have hk : k = 0 := by simpa using h₂
    rw [hk,zero_smul]
  · rintro ⟨y,k⟩
    obtain ⟨x,rfl⟩ := D.surjective_map_two y
    refine ⟨x + (k + D.exceptionalDegree x) • D.exceptionalClass,?_⟩
    change (IntegralHomology.map D.projection 2 _, -D.exceptionalDegree _) = _
    simp only [map_add,map_zsmul,D.map_exceptionalClass,
      D.exceptionalDegree_class,Prod.mk.injEq]
    simp
    exact zsmul_zero _

def homologyEquiv :
    IntegralHomology X 2 ≃ₗ[ℤ] (IntegralHomology D.Space 2 × ℤ) :=
  LinearEquiv.ofBijective _ D.bijective_map_prod

theorem homologyEquiv_apply (x : IntegralHomology X 2) :
    D.homologyEquiv x = (IntegralHomology.map D.projection 2 x, -D.exceptionalDegree x) := rfl

@[simp] theorem homologyEquiv_class : D.homologyEquiv D.exceptionalClass = (0,1) := by
  rw [D.homologyEquiv_apply,D.exceptionalDegree_class,D.map_exceptionalClass,neg_neg]

end Contraction

end ComplexGeometry
