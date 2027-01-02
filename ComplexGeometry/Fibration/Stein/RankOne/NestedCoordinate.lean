module

public import ComplexGeometry.Fibration.Stein.CurveQuotientChart
public import ComplexGeometry.Topology.Map.Components.FiberComponentSpace
import ComplexGeometry.Topology.Covering.Quotient.QuotientCoordinate
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Transport a scalar quotient chart from an open subset
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.FiberComponentSpace

open Module Topology

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]

variable {p : X → B} {W : Opens X} {V : Type} {q : W → V}
  (hs : ∀ y z, y ∈ W → p z = p y → z ∈ W)
  (he : ∀ y z : W, project p y.val = project p z.val ↔ project q y = project q z)

include hs he in
theorem exists_quotient_chart_of_slice {x : W} {Z : Opens W} (hx : x ∈ Z)
    (hsZ : project q ⁻¹' (project q '' (Z : Set W)) = (Z : Set W))
    {F : Z → ℂ} (hF : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ F) (ho : IsOpenMap F)
    (hsep : ∀ y z : Z, project q y.val = project q z.val ↔ F y = F z) :
    ∃ a : OpenPartialHomeomorph (FiberComponentSpace p) ℂ,
      project p x.val ∈ a.source ∧ IsCurveQuotientChart E (project p) a := by
  let U : Opens X := ⟨Subtype.val '' (Z : Set W),W.isOpenEmbedding'.isOpenMap _ Z.isOpen⟩
  have hxU : x.val ∈ U := mem_image_of_mem _ hx
  have hW : U ≤ W := by rintro _ ⟨u,_,rfl⟩; exact u.property
  have hZ (y : U) : Set.inclusion hW y ∈ Z := by
    obtain ⟨z,hz,he'⟩ := y.property
    exact (show z = Set.inclusion hW y from Subtype.ext he') ▸ hz
  let j : U → Z := fun y ↦ ⟨Set.inclusion hW y,hZ y⟩
  have hj : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ j :=
    fun y ↦ (ContMDiffAt.subtypeVal_comp_iff Z j y).mp (contMDiff_inclusion hW y)
  have hj' : IsOpenEmbedding j := (IsOpenEmbedding.of_comp_iff j Z.isOpenEmbedding').mp
    (IsOpenEmbedding.inclusion hW (U.isOpen.preimage continuous_subtypeVal))
  have hu : project p ⁻¹' (project p '' (U : Set X)) = (U : Set X) := by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro t ⟨_,⟨y,hy,rfl⟩,ht⟩
    let z : W := ⟨t,hs _ _ y.property (congrArg (base p) ht.symm)⟩
    exact ⟨z,hsZ.subset ⟨y,hy,(he y z).mp ht⟩,rfl⟩
  obtain ⟨a,ha,_,haj⟩ := exists_quotient_coordinate (isQuotientMap_project p) hu
    ⟨x,hxU⟩ (hF.comp hj).continuous (ho.comp hj'.isOpenMap) (fun y z ↦
      (he (j y).val (j z).val).trans (hsep (j y) (j z)))
  refine ⟨a,ha.symm.subset ⟨_,hxU,rfl⟩,U,ha.symm ▸ hu,?_⟩
  rw [funext haj]
  exact ⟨hF.comp hj,ho.comp hj'.isOpenMap⟩

end ComplexGeometry.FiberComponentSpace
