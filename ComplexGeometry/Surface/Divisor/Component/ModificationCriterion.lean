module

import ComplexGeometry.Surface.Divisor.Component.FiniteContractions
import ComplexGeometry.LineBundle.Canonical.JacobianRegular
import ComplexGeometry.Manifold.Modification.SingletonCriterion
public import ComplexGeometry.Manifold.Modification.FiniteCenterModification
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
import ComplexGeometry.LineBundle.Section.Identity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A modification criterion using two equations for each fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  {f : X → Y} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ f)
  [CompactSpace X] [ConnectedSpace X] [T2Space X] [T2Space Y] [Infinite Y]
  {ι : Type*} {H : LineCocycle E X ι}

include hf

theorem finite_infinite_fibers_of_surjective
    (d : finrank ℂ E = 2) (hs : Surjective f)
    (heq : ∀ y : Y, ∃ s t : H.sections, s ≠ 0 ∧ f ⁻¹' {y} = commonZeros s t) :
    {y | (f ⁻¹' {y}).Infinite}.Finite := by
  have hj := jacobianHom_ne_zero_of_surjective hf hf.continuous.isProperMap hs
  have D := IsCompactDivisor.of_dense (dense_nonzero hj)
  apply finite_infinite_fibers_of_equations (H := H) d D
  · intro x hx
    have he := (jacobianHom_ne_zero_iff hf x).mp hx
    refine ⟨he.localInverse.target, he.localInverse.open_target.mem_nhds he.localInverse_mem_target,?_⟩
    intro z hz w hw hzw
    exact (he.localInverse_left_inv hz).symm.trans
      ((congrArg he.localInverse hzw).trans (he.localInverse_left_inv hw))
  intro y
  obtain ⟨s,t,hn,hst⟩ := heq y
  exact ⟨s,t,IsCompactDivisor.of_dense (dense_nonzero hn),hst⟩

theorem isModificationOffFinite_of_fiber_equations
    (d : finrank ℂ E = 2) (hs : Surjective f)
    (heq : ∀ y : Y, ∃ s t : H.sections, s ≠ 0 ∧ f ⁻¹' {y} = commonZeros s t)
    (hr : ∀ y : Y, (f ⁻¹' {y}).Finite →
      ∃ x, f ⁻¹' {y} = {x} ∧ IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ f x) :
    IsModificationOffFinite E f :=
  isModificationOffFinite_of_regular_singletons hf hf.continuous.isProperMap hs
    (finite_infinite_fibers_of_surjective hf d hs heq)
    (fun y hy ↦ hr y (not_not.mp hy))

end ComplexGeometry
