module

public import ComplexGeometry.Topology.FiberBundle.Transport.ChangeMarking
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Continuous comparison of compact fiber markings
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry

open Topology

variable {X B F Z : Type} [TopologicalSpace X] [TopologicalSpace F] [TopologicalSpace Z]
  [T2Space X] [CompactSpace F] [T2Space Z]
  {p : X → B} {u v : Z → B}
  (e : ∀ t, F ≃ₜ ↥(p ⁻¹' {u t})) (d : ∀ t, F ≃ₜ ↥(p ⁻¹' {v t}))
  (h : ∀ t, u t = v t)
  (he : Continuous fun z : Z × F ↦ (e z.1 z.2).val)
  (hd : Continuous fun z : Z × F ↦ (d z.1 z.2).val)

include he hd in
theorem continuous_changeMarking :
    Continuous fun z : Z × F ↦ changeMarking (e z.1) (d z.1) (h z.1) z.2 := by
  let m : Z × F → Z × X := fun z ↦ (z.1,(d z.1 z.2).val)
  have hc : Continuous m := continuous_fst.prodMk hd
  have hm : IsProperMap m := isProperMap_of_comp_of_t2 hc continuous_fst
    (show IsProperMap (Prod.fst : Z × F → Z) from isProperMap_fst_of_compactSpace)
  have hi : Injective m := by
    rintro ⟨t,x⟩ ⟨s,y⟩ hxy
    obtain rfl : t = s := congrArg Prod.fst hxy
    exact Prod.ext rfl ((d t).injective (Subtype.ext (congrArg Prod.snd hxy)))
  have hb : Topology.IsClosedEmbedding m :=
    .of_continuous_injective_isClosedMap hc hi hm.isClosedMap
  let f (z : Z × F) := (z.1,changeMarking (e z.1) (d z.1) (h z.1) z.2)
  have hf : Continuous f := by
    rw [hb.isEmbedding.continuous_iff]
    simpa only [Function.comp_def,m,f,changeMarking_apply] using continuous_fst.prodMk he
  exact continuous_snd.comp hf

end ComplexGeometry
