module

import ComplexGeometry.Sheaf.Open.Restriction.OpenPresentation
public import ComplexGeometry.Analysis.Coordinate.BidiscScale
public import ComplexGeometry.Sheaf.Function.HolomorphicFunctions
public import Oka.SteinChartRestriction

/-!
# Stein bidiscs in arbitrary local holomorphic coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Oka Oka.Grauert Metric

variable {M : Type} [TopologicalSpace M]
  (e : OpenPartialHomeomorph M (ℂ × ℂ)) {r R : ℝ}

def coordinateBidisc (r R : ℝ) : Opens M :=
  ⟨e.source ∩ e ⁻¹' bidisc r R,e.isOpen_inter_preimage (isOpen_bidisc _ _)⟩

theorem mem_coordinateBidisc {x : M} :
    x ∈ coordinateBidisc e r R ↔ x ∈ e.source ∧ e x ∈ bidisc r R := Iff.rfl

theorem isOpenEmbedding_coordinateBidisc (r R : ℝ) :
    Topology.IsOpenEmbedding ((coordinateBidisc e r R).carrier.domRestrict e) := by
  let j : coordinateBidisc e r R → e.source := fun x ↦ ⟨x.val,x.property.1⟩
  have hj : Topology.IsOpenEmbedding j :=
    (e.open_source.isOpenEmbedding_subtypeVal.of_comp_iff j).mp
      (coordinateBidisc e r R).isOpen.isOpenEmbedding_subtypeVal
  exact e.isOpenEmbedding_restrict.comp hj

theorem secondCountable_coordinateBidisc (r R : ℝ) :
    SecondCountableTopology (coordinateBidisc e r R) :=
  (isOpenEmbedding_coordinateBidisc e r R).isInducing.secondCountableTopology

theorem coordinateBidisc_mono {s S : ℝ} (h : s ≤ r) (k : S ≤ R) :
    coordinateBidisc e s S ≤ coordinateBidisc e r R := fun _ hx ↦
  ⟨hx.1,ball_subset_ball h hx.2.1,ball_subset_ball k hx.2.2⟩

theorem steinOpen_coordinateBidisc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E M] (he : ∀ x ∈ e.source, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ e x)
    (he' : ∀ z ∈ e.target, ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,E) ∞ e.symm z)
    (hr : 0 < r) (hR : 0 < R) (ht : bidisc r R ⊆ e.target) :
    SteinOpen (holomorphicFunctions E M) (coordinateBidisc e r R) := by
  let U := coordinateBidisc e r R
  let l := bidiscScale hr hR
  let u := l.symm ∘ e
  let v := e.symm ∘ l
  have h : Topology.IsOpenEmbedding (U.carrier.domRestrict u) :=
    l.symm.toHomeomorph.isOpenEmbedding.comp (isOpenEmbedding_coordinateBidisc e r R)
  have hu (x : M) (hx : x ∈ U) : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,Fin 2 → ℂ) ∞ u x :=
    l.symm.contDiff.contMDiff.contMDiffAt.comp x (he x hx.1)
  have hv (x : M) (hx : x ∈ U) : ContMDiffAt 𝓘(ℂ,Fin 2 → ℂ) 𝓘(ℂ,E) ∞ v (u x) := by
    apply ContMDiffAt.comp _ _ l.contDiff.contMDiff.contMDiffAt
    simp only [u,Function.comp_apply,l.apply_symm_apply]
    exact he' (e x) (e.map_source hx.1)
  have hi (x : M) (hx : x ∈ U) : v (u x) = x := by
    simp only [v,u,Function.comp_apply,l.apply_symm_apply,e.left_inv hx.1]
  apply steinOpen_of_presentation_ball (holomorphicFunctions_open_presentation h hu hv hi)
    (z := 0) (r := 1) zero_lt_one
  ext y
  rw [← bidiscScale_mem hr hR]
  change _ ↔ l y ∈ bidisc r R
  constructor
  · rintro ⟨x,rfl⟩
    change l (l.symm (e x.val)) ∈ bidisc r R
    rw [l.apply_symm_apply]
    exact x.property.2
  · intro hy
    have h₁ := e.right_inv (ht hy)
    refine ⟨⟨e.symm (l y),e.map_target (ht hy),?_⟩,?_⟩
    · change e (e.symm (l y)) ∈ bidisc r R
      rwa [h₁]
    · change l.symm (e (e.symm (l y))) = y
      rw [h₁,l.symm_apply_apply]

end ComplexGeometry
