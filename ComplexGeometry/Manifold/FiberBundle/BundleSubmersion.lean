module

import ComplexGeometry.Manifold.FiberBundle.BundleSection
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import ComplexGeometry.Manifold.FiberBundle.Basic

/-!
# Surjectivity of the differential of a holomorphic fiber bundle
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsHolomorphicFiberBundle

variable {E D W F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace F] [ChartedSpace W F]
  {Y B : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
  [TopologicalSpace B] [ChartedSpace D B]
  {f : Y → B} (h : IsHolomorphicFiberBundle E D W F f)

include h

theorem surjective_mfderiv (y : Y) :
    Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,D) f y) := by
  obtain ⟨s,hs,hd,he⟩ := h.exists_local_section_through y
  have hr : f ∘ s =ᶠ[𝓝 (f y)] id := he
  have hder := hr.mfderiv_eq (I := 𝓘(ℂ,D)) (I' := 𝓘(ℂ,D))
  rw [mfderiv_comp _ (h.1.mdifferentiableAt (by simp))
    (hd.mdifferentiableAt (by simp)), mfderiv_id] at hder
  intro w
  let v : E := mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) s (f y) w
  have hval : (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,D) f (s (f y)) v : D) = w :=
    DFunLike.congr_fun hder w
  rw [hs] at hval
  exact ⟨v,hval⟩

end ComplexGeometry.IsHolomorphicFiberBundle
