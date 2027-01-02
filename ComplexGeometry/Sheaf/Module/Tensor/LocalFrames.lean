module

import ComplexGeometry.Sheaf.Module.Coordinates.TupleLocalTest
import ComplexGeometry.Sheaf.Module.Coordinates.TupleReindex
public import ComplexGeometry.Sheaf.Module.Rank.LocalFrames
import ComplexGeometry.Sheaf.Module.Tensor.Frame
public import ComplexGeometry.Sheaf.Module.Tensor.Basic
import ComplexGeometry.Sheaf.Module.Coordinates.TupleCoordinates

/-!
# Local frames of a tensor product

The products of the members of two frames form a frame, so ranks multiply.
-/

@[expose] public noncomputable section

open TopologicalSpace

namespace ComplexGeometry.HolomorphicModule

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {U : Opens X}
  {I J : Type} [Fintype I] [Fintype J] {s : J → onOpen A U} {t : I → onOpen B U}

/-- The products of the members of two frames form a frame of the tensor product. The first index
belongs to the second factor, as in `frameTensorEquiv`. -/
theorem isFreeTuple_sectionTensor (hs : IsFreeTuple s) (ht : IsFreeTuple t) :
    IsFreeTuple (fun p : I × J ↦ sectionTensor (s p.2) (t p.1)) :=
  isFreeTuple_of_locally_bijective fun _ hx ↦ ⟨U, hx, fun V h _ ↦ by
    let c : (I × J → HolomorphicFunction E V) ≃ (I → onOpen A V) :=
      (Equiv.curry I J _).trans (Equiv.piCongrRight fun _ ↦ (hs.coeff h).symm.toEquiv)
    have hc (f : I × J → HolomorphicFunction E V) (i : I) :
        c f i = ∑ j, f (i, j) • restrict A h (s j) :=
      (hs.coeff h).symm_apply_eq.mpr (hs.coeff_sum h fun j ↦ f (i, j)).symm
    convert (c.trans (frameTensorEquiv A ht h).toEquiv).bijective using 1
    funext f
    refine Eq.symm ((frameTensorEquiv_apply ht h (c f)).trans ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc]
    refine (LinearMap.congr_fun (map_sum (sectionTensorLinear A B V) _ _) _).trans ?_
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [restrict_sectionTensor]
    exact LinearMap.congr_fun ((sectionTensorLinear A B V).map_smul _ _) _⟩

/-- Ranks multiply in a tensor product of modules with local frames. -/
theorem HasLocalFrames.moduleTensor {r q : ℕ} (hA : HasLocalFrames A r)
    (hB : HasLocalFrames B q) : HasLocalFrames (moduleTensor A B) (r * q) := fun x ↦ by
  obtain ⟨U, hU, s, hs⟩ := hA x
  obtain ⟨V, hV, t, ht⟩ := hB x
  exact ⟨U ⊓ V, ⟨hU, hV⟩, (isFreeTuple_sectionTensor (hs.restrict (inf_le_left : U ⊓ V ≤ U))
    (ht.restrict (inf_le_right : U ⊓ V ≤ V))).exists_fin (by simp [mul_comm])⟩

end ComplexGeometry.HolomorphicModule
