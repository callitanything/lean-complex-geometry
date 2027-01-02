module

import ComplexGeometry.Surface.Inoue.Upper.Bundle
import ComplexGeometry.Surface.Inoue.Map.Equivalence
import ComplexGeometry.Manifold.FiberBundle.BundleFiberAtlas
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Fibration.RegularValue.RegularValues
public import ComplexGeometry.Surface.Inoue.Basic
import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues
import ComplexGeometry.Surface.Inoue.Upper.AnalyticExtension

/-!
# One Inoue fiber in a holomorphically locally trivial family

This case does not need a deformation theorem. Away from a closed
discrete set of values the given projection is a holomorphic bundle.
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry.IsHolomorphicFiberBundle

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  {X B F : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [TopologicalSpace F] [ChartedSpace W F] [IsManifold 𝓘(ℂ,W) ∞ F]
  {f : X → B} (e : E ≃ₗ[ℂ] G × ℂ) (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f) {b : B}

/-- Test the type of the model fiber on the actual regular level set
of the ambient map, using the regular fiber atlas. -/
theorem isInoueSurface_iff_regularFiber {U : Opens B}
    (h : IsHolomorphicFiberBundle E ℂ W F (tubeProjection hf.continuous U))
    (hb : b ∈ U) (hr : ∀ x, f x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) f x)) :
    letI := (regularFiberAtlas e hf b hr).chartedSpace
    IsInoueSurface W F ↔ IsInoueSurface G ↥(f ⁻¹' {b}) := by
  let := (regularFiberAtlas e hf b hr).chartedSpace
  let := (regularFiberAtlas e hf b hr).isManifold
  obtain ⟨d⟩ := h.exists_regularFiberEquiv e hf hb hr
  exact ⟨fun hs ↦ hs.of_diffeomorph d, fun hs ↦ hs.of_diffeomorph d.symm⟩

variable [ConnectedSpace X]

theorem firstBettiNumber_pos_of_inoue_fiber {U : Opens B}
    (h : IsHolomorphicFiberBundle E ℂ W F (tubeProjection hf.continuous U))
    (hd : IsDiscrete (U : Set B)ᶜ) (hb : b ∈ U)
    (hr : ∀ x, f x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) f x))
    (hs : letI := (regularFiberAtlas e hf b hr).chartedSpace
          IsInoueSurface G ↥(f ⁻¹' {b})) :
    0 < firstBettiNumber X := by
  have hF := (h.isInoueSurface_iff_regularFiber e hf hb hr).mpr hs
  exact (h.isLocallyUpperFamily_of_inoue hF).firstBettiNumber_pos_of_fibers hf hd ⟨b,hb⟩

theorem not_isInoueSurface_regularFiber (hp : IsProperMap f)
    (h : IsHolomorphicFiberBundle E ℂ W F
      (tubeProjection hf.continuous (regularValueOpen e hf hp)))
    (hX : firstBettiNumber X = 0)
    (hr : ∀ x, f x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) f x)) :
    letI := (regularFiberAtlas e hf b hr).chartedSpace
    ¬ IsInoueSurface G ↥(f ⁻¹' {b}) := by
  intro hs
  exact (h.firstBettiNumber_pos_of_inoue_fiber e hf
    (isDiscrete_compl_regularValueOpen_curve hf e hp)
    ((mem_regularValueOpen e hf hp b).mpr hr) hr hs).ne' hX

end ComplexGeometry.IsHolomorphicFiberBundle
