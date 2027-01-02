module

public import ComplexGeometry.Sheaf.Open.Restriction.ResolutionRestriction
import ComplexGeometry.Sheaf.DirectImage.Vanishing.LocalDirectImageCriterion
public import ComplexGeometry.Sheaf.Coherent.Grauert

/-!
# Testing higher direct images on neighborhoods of a fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N] [ChartedSpace F N]
  {p : M → N} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

open Oka Oka.AnalyticSheaf Oka.Grauert Oka.Transfer Oka.Grauert.Resolution

variable (J : InjectiveResolution A)

/-- The smaller open need only contain the fiber. Closedness of the map
then gives a smaller tube inside that open. -/
theorem isZero_higherDirectImage_of_exactAfter (hclosed : IsClosedMap p) (n : ℕ)
    (h : ∀ (z : N) (U : Opens M), p ⁻¹' {z} ⊆ U →
      ∃ (V : Opens M) (i : V ≤ U), p ⁻¹' {z} ⊆ V ∧ ExactAfter J i n) :
    IsZero (higherDirectImage hp A (n+1)) := by
  apply (isZero_higherDirectImage_iff hp J n).mpr
  intro D x hx z hz
  obtain ⟨V,i,hV,he⟩ := h z (fiberTube hp.continuous D)
    (fun y hy ↦ show p y ∈ D from (show p y = z from hy).symm ▸ hz)
  let W : Opens N := D ⊓ ⟨(p '' (V : Set M)ᶜ)ᶜ,(hclosed _ V.isOpen.isClosed_compl).isOpen_compl⟩
  have hw : z ∈ W := by
    refine ⟨hz,?_⟩
    rintro ⟨y,hy,rfl⟩
    exact hy (hV (mem_preimage.mpr rfl))
  have hj : fiberTube hp.continuous W ≤ V := by
    intro y hy
    by_contra hn
    exact hy.2 (mem_image_of_mem p hn)
  obtain ⟨t,ht⟩ := he x hx
  refine ⟨W,inf_le_left,hw,rst _ hj t,?_⟩
  rw [action_res,ht,rst_rst]

end ComplexGeometry
