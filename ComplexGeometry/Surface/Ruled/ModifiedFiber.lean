module

import ComplexGeometry.Surface.Ruled.BundleCriterion
public import ComplexGeometry.Manifold.Modification.FiniteCenterModification
import ComplexGeometry.Fibration.Connected.GeneralFibers
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Manifold.FiberBundle.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Parametrizing the general fibers after a modification over a finite set
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped RiemannSphere

variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [TopologicalSpace Z] [ChartedSpace E Z] [T2Space Z]
  {π : Y → Z}
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]

theorem IsModificationOffFinite.exists_rational_fibers
    (hπ : IsModificationOffFinite E π) {f : Z → B}
    (hf : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere f) :
    ∃ A : Set B, A.Finite ∧ ∀ b ∉ A,
      ∃ i : RiemannSphere → Y, ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i ∧
      range i = (f ∘ π) ⁻¹' {b} := by
  obtain ⟨S,σ,hS,hσ,hr,hl,_⟩ := hπ.inverse
  refine ⟨f '' S,hS.image f,fun b hb ↦ ?_⟩
  obtain ⟨i,hi,he⟩ := hf.rational_fibers b
  have hx : ∀ z, f z = b → z ∈ Sᶜ := fun z hz h ↦ hb ⟨z,h,hz⟩
  have hi' (w) : f (i w) = b := by
    change i w ∈ f ⁻¹' {b}
    rw [← he]
    exact mem_range_self w
  refine ⟨σ ∘ i,fun w ↦ (hσ ⟨_,hx _ (hi' w)⟩).contMDiffAt.comp w (hi.holomorphic w),?_⟩
  ext y
  constructor
  · rintro ⟨w,rfl⟩
    change f (π (σ (i w))) = b
    rw [hr _ (hx _ (hi' w)),hi']
  · intro hy
    change f (π y) = b at hy
    obtain ⟨w,hw⟩ := show π y ∈ range i by rw [he]; exact hy
    exact ⟨w,(congrArg σ hw).trans (hl y (hx _ hy))⟩

theorem IsModificationOffFinite.exists_rational_fiber [Nonempty B] [T1Space B]
    (hπ : IsModificationOffFinite E π) {f : Z → B}
    (hf : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere f) :
    ∃ b, ∃ i : RiemannSphere → Y, ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i ∧
      range i = (f ∘ π) ⁻¹' {b} := by
  obtain ⟨A,hA,h⟩ := hπ.exists_rational_fibers hf
  let : Infinite B := infinite_curve B
  obtain ⟨b,hb⟩ := hA.exists_notMem
  exact ⟨b,h b hb⟩

end ComplexGeometry
