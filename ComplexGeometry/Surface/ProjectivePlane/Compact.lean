module

import ComplexGeometry.Surface.ProjectivePlane.Charts
public import ComplexGeometry.Surface.ProjectivePlane.Coordinates
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-!
# Connectedness and compactness of the projective plane
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.ProjectivePlane

open Projectivization

theorem planeConnectedSpace : ConnectedSpace ProjectivePlane := by
  let p : ProjectivePlane := mk ℂ 1 one_ne_zero
  have hp : p ∈ ⋂ i, patch i :=
    mem_iInter.mpr fun i ↦ (mem_patch_mk i 1 one_ne_zero).mpr one_ne_zero
  have hu : ⋃ i, patch i = univ :=
    eq_univ_of_forall fun q ↦ mem_iUnion.mpr (exists_mem_patch q)
  apply connectedSpace_iff_univ.mpr
  refine ⟨⟨p,trivial⟩,hu ▸ isPreconnected_iUnion ⟨p,hp⟩ ?_⟩
  intro i
  have he : range (affine i).symm = patch i := by
    ext q
    refine ⟨?_,fun h ↦ ⟨_,(affine i).left_inv h⟩⟩
    rintro ⟨z,rfl⟩
    exact (affine i).map_target (show z ∈ univ from trivial)
  rw [← he]
  exact isPreconnected_range (show Continuous (affine i).symm from
    continuousOn_univ.mp (affine i).symm.continuousOn)

theorem planeCompactSpace : CompactSpace ProjectivePlane := by
  let S := Metric.sphere (0 : Fin 3 → ℂ) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hv (v : S) : v.val ≠ 0 := by
    have ht := v.property
    unfold S at ht
    rw [Metric.mem_sphere,dist_zero_right] at ht
    exact norm_ne_zero_iff.mp (by rw [ht]; exact one_ne_zero)
  let f := fun v : S ↦ mk ℂ v.val (hv v)
  have hf : Continuous f := continuous_mk continuous_subtypeVal hv
  suffices hs : Surjective f from ⟨hs.range_eq ▸ isCompact_range hf⟩
  intro p
  let a : ℂ := (‖p.rep‖ : ℂ)⁻¹
  have hn := norm_ne_zero_iff.mpr p.rep_ne_zero
  have hm : a • p.rep ∈ S := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul]
    simp [a,hn]
  exact ⟨⟨_,hm⟩, ((mk_eq_mk_iff' ℂ _ _ (hv ⟨_,hm⟩) p.rep_ne_zero).mpr ⟨a,rfl⟩).trans
    p.mk_rep⟩

attribute [scoped instance] planeConnectedSpace planeCompactSpace

end ComplexGeometry.ProjectivePlane
