module

import ComplexGeometry.Curve.Normalization.Lift
public import ComplexGeometry.Curve.Normalization.Basic

/-!
# Uniqueness of the normalization over a curve with isolated singularities
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {S : Set X} {i : B → X} {x : X} {b : B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] {A : Type} [TopologicalSpace A]
  [ChartedSpace ℂ A] [IsManifold 𝓘(ℂ) ∞ A] [T2Space A] {j : A → X}

namespace IsCurveNormalization

variable (h : IsCurveNormalization E S i) (k : IsCurveNormalization E S j)
  (hr : ∀ x ∈ S, ∀ᶠ y in 𝓝[≠] x, y ∈ S → IsHolomorphicSliceAt ℂ ℂ E S y)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ) ∞ B] in
include h hr in
theorem eventually_smooth (b : B) :
    ∀ᶠ z in 𝓝[≠] b, IsHolomorphicSliceAt ℂ ℂ E S (i z) := by
  have he := hr _ (h.mem b)
  rw [eventually_nhdsWithin_iff] at he
  filter_upwards [((h.holomorphic b).continuousAt.eventually he).filter_mono nhdsWithin_le_nhds,
    h.eventually_ne b] with y hy hy'
  exact hy hy' (h.mem y)

include hr h k in
theorem existsUnique_factor :
    ∃! g : A → B, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g ∧ i ∘ g = j :=
  h.existsUnique_lift k.holomorphic k.mem (k.eventually_smooth hr)

include hr h k in
theorem existsUnique_equiv :
    ∃! e : A ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ B, i ∘ e = j := by
  obtain ⟨g,⟨hg,hg'⟩,hu⟩ := h.existsUnique_factor k hr
  obtain ⟨f,⟨hf,hf'⟩,_⟩ := k.existsUnique_factor h hr
  have h₁ : f ∘ g = id := (k.existsUnique_factor k hr).unique
    ⟨hf.comp hg,by rw [← comp_assoc,hf',hg']⟩ ⟨contMDiff_id,comp_id _⟩
  have h₂ : g ∘ f = id := (h.existsUnique_factor h hr).unique
    ⟨hg.comp hf,by rw [← comp_assoc,hg',hf']⟩ ⟨contMDiff_id,comp_id _⟩
  let e : A ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ B :=
    ⟨⟨g,f,fun a ↦ congrFun h₁ a,fun b ↦ congrFun h₂ b⟩, hg, hf⟩
  refine ⟨e,hg',fun d hd ↦ ?_⟩
  exact Diffeomorph.ext (fun a ↦ congrFun (hu d ⟨d.contMDiff,hd⟩) a)

end IsCurveNormalization

end ComplexGeometry
