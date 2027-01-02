module

import ComplexGeometry.Surface.Ruled.Bundle
import ComplexGeometry.Manifold.FiberBundle.BundleSubmersion
public import ComplexGeometry.Fibration.RegularFiber.FiberCoordinate
public import ComplexGeometry.Manifold.FiberBundle.Basic
public import ComplexGeometry.Surface.Exceptional.Basic
import ComplexGeometry.Manifold.FiberBundle.BundleChart
import ComplexGeometry.Manifold.Immersion.EquationRetraction

/-!
# Recognizing holomorphic bundles with fiber the projective line
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
  {B : Type} {p : M → B}

theorem IsHolomorphicFiberCoordinate.isEmbeddedRationalCurve {b : B}
    {i : RiemannSphere → M} (h : IsHolomorphicFiberCoordinate E ℂ p b i) :
    IsEmbeddedRationalCurve E i := by
  refine ⟨h.1,(h.1.continuous.isClosedEmbedding h.injective).isEmbedding,?_⟩
  obtain ⟨hi,hp,k,hk,hk'⟩ := h
  intro z
  have he := modelDifferential_comp_of_retraction (hi z) (hk' _ (hp z)).2 (Eventually.of_forall hk)
  change Injective (modelDifferential ℂ E i z)
  intro a b hab
  have hl := congrArg (modelDifferential E ℂ k (i z)) hab
  rwa [← LinearMap.comp_apply,← LinearMap.comp_apply,he,LinearMap.id_apply,LinearMap.id_apply] at hl

variable [TopologicalSpace B] [ChartedSpace ℂ B]

theorem IsHolomorphicFiberBundle.rational_fibers
    (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) :
    ∀ b : B, ∃ i : RiemannSphere → M, IsEmbeddedRationalCurve E i ∧
    range i = p ⁻¹' {b} := by
  intro b
  obtain ⟨U,hu,⟨t⟩⟩ := h.exists_chart b
  have hc := t.coordinate hu
  refine ⟨t.coord b,hc.isEmbeddedRationalCurve,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z,rfl⟩
    exact hc.2.1 z
  · exact fun _ hy ↦ hc.exists_preimage hy

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]

theorem isHolomorphicFiberBundle_sphere_iff (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
    (hpr : IsProperMap p) (d : finrank ℂ E = 2) :
    IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p ↔
      (∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) ∧
      ∀ b : B, ∃ i : RiemannSphere → M, IsEmbeddedRationalCurve E i ∧
        range i = p ⁻¹' {b} :=
  ⟨fun h ↦ ⟨h.surjective_mfderiv,h.rational_fibers⟩,
    fun h ↦ isHolomorphicFiberBundle_of_rational_fibers hp hpr h.1 h.2 d⟩

end ComplexGeometry
