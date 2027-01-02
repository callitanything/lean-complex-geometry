module

import ComplexGeometry.Manifold.Open.OpenRestriction
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import ComplexGeometry.Manifold.Product.ProductCharts
import ComplexGeometry.Manifold.Quotient.PartialQuotient

/-!
# Partial trivializations from biholomorphic products on open tubes
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E D W M B F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace D B]
  [TopologicalSpace F] [ChartedSpace W F] {p : M → B}

theorem exists_partialDiffeomorph_of_fiberTube_product (hp : Continuous p) {U : Opens B}
    (hu : Nonempty (fiberTube hp U))
    (d : Diffeomorph 𝓘(ℂ,E) (𝓘(ℂ,D).prod 𝓘(ℂ,W)) (fiberTube hp U) (U × F) ∞)
    (hd : ∀ x, (d x).1 = tubeProjection hp U x) :
    ∃ e : PartialDiffeomorph 𝓘(ℂ,E) (𝓘(ℂ,D).prod 𝓘(ℂ,W)) M (B × F) ∞,
      e.source = p ⁻¹' U ∧ e.target = (U : Set B) ×ˢ univ ∧
      ∀ x ∈ e.source, (e x).1 = p x := by
  let j : U × F → B × F := Prod.map Subtype.val id
  have hj : IsLocalDiffeomorph (𝓘(ℂ,D).prod 𝓘(ℂ,W)) (𝓘(ℂ,D).prod 𝓘(ℂ,W)) ∞ j :=
    isLocalDiffeomorph_prod (isLocalDiffeomorph_subtypeVal U)
      (Diffeomorph.refl 𝓘(ℂ,W) F ∞).isLocalDiffeomorph
  have hjd : IsLocalDiffeomorph 𝓘(ℂ,E) (𝓘(ℂ,D).prod 𝓘(ℂ,W)) ∞ (j ∘ d) :=
    fun x ↦ (d.isLocalDiffeomorph x).comp _ _ (hj (d x))
  have hi : Injective (j ∘ d) :=
    (Subtype.val_injective.prodMap injective_id).comp d.injective
  obtain ⟨e,h₁,h₂,h₃⟩ := exists_partialDiffeomorph_of_same_fibers
    (isLocalDiffeomorph_subtypeVal (fiberTube hp U)) hjd isOpen_univ univ_nonempty
    (fun x _ y _ ↦ Subtype.val_injective.eq_iff.trans hi.eq_iff.symm)
  refine ⟨e,?_,?_,?_⟩
  · rw [h₁,image_univ,Subtype.range_val]
    rfl
  · rw [h₂,image_univ,range_comp,show range d = univ from d.surjective.range_eq,image_univ]
    ext ⟨b,z⟩
    constructor
    · rintro ⟨⟨u,t⟩,h⟩
      exact ⟨(show u.val = b from congrArg Prod.fst h) ▸ u.property,mem_univ _⟩
    · exact fun h ↦ ⟨(⟨b,h.1⟩,z),rfl⟩
  · rw [h₁]
    rintro _ ⟨x,hx,rfl⟩
    rw [h₃ x hx]
    exact congrArg Subtype.val (hd x)

end ComplexGeometry
