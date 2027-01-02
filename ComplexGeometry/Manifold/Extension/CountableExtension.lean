module

import ComplexGeometry.Analysis.Removable.CountableRemovable
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Analysis.Complex.Basic

/-!
# Removal of a countable exceptional set for continuous maps of complex manifolds
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F X Z : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℂ,F) ∞ Z]

theorem contMDiffOn_of_countable_exception {f : X → Z} {U S : Set X}
    (ho : IsOpen U) (hc : ContinuousOn f U) (hS : S.Countable)
    (hd : ∀ x ∈ U, x ∉ S → MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) f x) :
    ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f U := by
  intro x hx
  let s := chartAt E x
  let t := chartAt F (f x)
  let V := U ∩ f ⁻¹' t.source
  let W := s.target ∩ s.symm ⁻¹' V
  have hv : IsOpen V := hc.isOpen_inter_preimage ho t.open_source
  have hw : IsOpen W := s.isOpen_inter_preimage_symm hv
  have h₀ : s x ∈ W := by
    refine ⟨s.map_source (mem_chart_source E x),?_⟩
    change s.symm (s x) ∈ V
    rw [s.left_inv (mem_chart_source E x)]
    exact ⟨hx,mem_chart_source F (f x)⟩
  let g := t ∘ f ∘ s.symm
  have hg : ContinuousOn g W := t.continuousOn.comp
    (hc.comp (s.continuousOn_invFun.mono inter_subset_left) (fun _ h ↦ h.2.1)) (fun _ h ↦ h.2.2)
  have ha : AnalyticAt ℂ g (s x) := by
    refine analyticOnNhd_of_countable_exception hw hg (hS.image s) ?_ _ h₀
    intro w h hne
    have hs : s.symm w ∉ S := fun hu ↦ hne ⟨_,hu,s.right_inv h.1⟩
    have h₁ : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ s.symm w :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) h.1
    have h₂ : ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ,F) ∞ t (f (s.symm w)) :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (f x)) h.2.2
    exact ((h₂.mdifferentiableAt (by simp)).comp w
      ((hd _ h.2.1 hs).comp w (h₁.mdifferentiableAt (by simp)))).differentiableAt
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff_target]
  refine ⟨hc.continuousAt (ho.mem_nhds hx),?_⟩
  rw [contMDiffAt_iff_source]
  exact (ha.contDiffAt (n := ∞)).contMDiffAt.contMDiffWithinAt

theorem contMDiff_of_countable_exception {f : X → Z} {S : Set X}
    (hc : Continuous f) (hS : S.Countable)
    (hd : ∀ x ∉ S, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) f x) :
    ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f :=
  contMDiffOn_univ.mp
    (contMDiffOn_of_countable_exception isOpen_univ hc.continuousOn hS (fun x _ ↦ hd x))

end ComplexGeometry
