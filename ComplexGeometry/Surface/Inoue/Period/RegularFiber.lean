module

import ComplexGeometry.Surface.Inoue.Family.ModelFiber
import ComplexGeometry.Surface.Inoue.Upper.Family.PatchFiber
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Surface.Inoue.Family.Models
import ComplexGeometry.Manifold.FiberBundle.BundleTrivialization

/-!
# Recognizing a regular Inoue fiber from a local analytic model
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [LocallyCompactSpace B]
  {π : C(X,B)} {b : B}

theorem HasInoueModelAt.exists_patch (h : HasInoueModelAt E π b) :
    ∃ P : UpperPatch 𝓘(ℂ,E) π, b ∈ P.base := by
  obtain ⟨U,hb,hU⟩ := h
  have := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨p,hp⟩ := hU.exists_upperFamilyCover
  exact ⟨UpperPatch.ofCover hp,hb⟩

theorem HasInoueModelAt.isPathConnected_fiber (h : HasInoueModelAt E π b) :
    IsPathConnected (π ⁻¹' {b}) := by
  obtain ⟨P,hb⟩ := h.exists_patch
  exact P.isPathConnected_fiber hb

theorem IsHolomorphicFiberBundle.hasLocalInoueModels {Y : Type}
    [TopologicalSpace Y] [ChartedSpace (ℂ × ℂ) Y] {f : X → B}
    (h : IsHolomorphicFiberBundle E ℂ (ℂ × ℂ) Y f) (hY : IsInoueSurface (ℂ × ℂ) Y) :
    HasLocalInoueModels E (⟨f,h.1.continuous⟩ : C(X,B)) := by
  intro b
  obtain ⟨V,hb,⟨t⟩⟩ := h.exists_chart b
  let U : Opens B := ⟨V,t.isOpen⟩
  have := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  exact ⟨U,hb,.product hY (HolomorphicBundleChart.fiberTubeEquiv (U := U) t h.1)
    (HolomorphicBundleChart.tubeProjection_fiberTubeEquiv (U := U) t h.1)⟩

variable [IsManifold 𝓘(ℂ,E) ∞ X] {f : X → B} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f)
  (h : HasInoueModelAt E (⟨f,hf.continuous⟩ : C(X,B)) b)

include h

theorem HasInoueModelAt.regular (x : X) (hx : f x = b) :
    Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) f x) := by
  obtain ⟨P,hb⟩ := h.exists_patch
  exact P.surjective_mfderiv hf x (show f x ∈ P.base from hx.symm ▸ hb)

theorem HasInoueModelAt.isInoueSurface_regularFiber [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (e : E ≃ₗ[ℂ] F × ℂ) :
    letI := (regularFiberAtlas e hf b (h.regular hf)).chartedSpace
    IsInoueSurface F ↥(f ⁻¹' {b}) :=
  h.isInoueSurface e hf (h.regular hf)

end ComplexGeometry
