module

public import Mathlib.Topology.Covering.Basic

/-!
# Restrict a covering over an open part of the parameter space
-/

public section

open Set TopologicalSpace

namespace ComplexGeometry

variable {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
  {π : X → B} {U V : Opens B} {p : A × U → X}

theorem isCoveringMapOn_openInclusion (hπ : Continuous π)
    (hp : IsCoveringMapOn p (π ⁻¹' (U : Set B)))
    (h : ∀ z, π (p z) = z.2.val) (hv : V ≤ U) :
    IsCoveringMapOn (fun z : A × V ↦ p (z.1, ⟨z.2.val, hv z.2.property⟩))
      (π ⁻¹' (V : Set B)) := by
  let S : Set X := π ⁻¹' (V : Set B)
  have hS : IsOpen S := V.isOpen.preimage hπ
  have hpS : IsCoveringMapOn p S := hp.mono (preimage_mono hv)
  let e : A × V ≃ₜ p ⁻¹' S :=
    { toFun := fun z ↦ ⟨(z.1, ⟨z.2.val, hv z.2.property⟩), by
        change π (p _) ∈ V
        rw [h]
        exact z.2.property⟩
      invFun := fun z ↦ (z.val.1, ⟨z.val.2.val, by
        have hz := z.property
        change π (p z.val) ∈ V at hz
        rwa [h] at hz⟩)
      left_inv := by intro z; cases z; rfl
      right_inv := by intro z; cases z; rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hc := (hpS.isCoveringMap_restrictPreimage S).comp_homeomorph e
  change IsCoveringMapOn (Subtype.val ∘ S.restrictPreimage p ∘ e) S
  intro x hx
  exact ((hc ⟨x, hx⟩).subtypeVal_comp S hS).to_isEvenlyCovered_preimage

theorem isCoveringMap_codRestrict (hp : IsCoveringMapOn p (π ⁻¹' (U : Set B)))
    (h : ∀ z, π (p z) ∈ U) :
    IsCoveringMap (fun z ↦ (⟨p z, h z⟩ : π ⁻¹' (U : Set B))) := by
  have heq : p ⁻¹' (π ⁻¹' (U : Set B)) = Set.univ := by
    ext z
    simp only [mem_preimage, mem_univ, iff_true]
    exact h z
  let e := (Homeomorph.Set.univ (A × U)).symm.trans (Homeomorph.setCongr heq).symm
  have hc := (hp.isCoveringMap_restrictPreimage (π ⁻¹' (U : Set B))).comp_homeomorph e
  convert hc using 1
  funext z
  apply Subtype.ext
  rfl

end ComplexGeometry
