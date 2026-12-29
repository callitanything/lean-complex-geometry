module

public import ComplexGeometry.Fibration.Stein.FibreComponentAtlas

/-!
# Local scalar descriptions of a fibre component quotient
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.FibreComponentSpace

open Module Topology

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]

/-- A scalar coordinate on a saturated open. A scalar fibre can contain
several fibres of the original map, but its connected subsets lie in
individual fibres. -/
structure ScalarSlice (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] (p : X → B) where
  domain : Opens X
  saturated : ∀ x y, x ∈ domain → p y = p x → y ∈ domain
  coord : domain → ℂ
  holomorphic : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ coord
  isOpenMap : IsOpenMap coord
  factor : ∀ x y : domain, p y.val = p x.val → coord y = coord x
  on_level : ∀ (S : Set domain), IsPreconnected S → ∀ x ∈ S, ∀ y ∈ S,
    (∀ z ∈ S, coord z = coord x) → p y.val = p x.val

namespace ScalarSlice

variable {p : X → B} (D : ScalarSlice E p)
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

/-- Inside a scalar level set each original fibre is relatively open. -/
theorem isOpen_fibre_in_level (x : D.domain) :
    IsOpen {y : ↥(D.coord ⁻¹' {D.coord x}) | p y.val.val = p x.val} := by
  let F := D.coord ⁻¹' {D.coord x}
  let := locallyConnectedSpace_fibre D.holomorphic (D.coord x)
  rw [isOpen_iff_mem_nhds]
  intro y hy
  apply mem_of_superset (isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := y)))
  intro z hz
  have hc := (isPreconnected_connectedComponent (x := y)).image (Subtype.val : F → D.domain)
    continuous_subtypeVal.continuousOn
  refine (D.on_level _ hc _ (mem_image_of_mem _ mem_connectedComponent) _
    (mem_image_of_mem _ hz) ?_).trans hy
  rintro _ ⟨w,_,rfl⟩
  exact (show D.coord w.val = D.coord x from w.property).trans
    (show D.coord y.val = D.coord x from y.property).symm

end ScalarSlice

end ComplexGeometry.FibreComponentSpace
