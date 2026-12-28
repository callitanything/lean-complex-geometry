module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# A covering induced by a continuous family of fibre coordinates
-/

public section

open Function Set

namespace ComplexGeometry

theorem isCoveringMap_pullback {D Y B : Type*} [TopologicalSpace D] [TopologicalSpace Y]
    [TopologicalSpace B] {q : D → B} {f : Y → B} (hq : IsCoveringMap q) (hf : Continuous f) :
    IsCoveringMap (fun z : {z : D × Y // q z.1 = f z.2} ↦ z.val.2) := by
  classical
  let T := {z : D × Y // q z.1 = f z.2}
  let r : T → Y := fun z ↦ z.val.2
  intro y
  suffices h : IsEvenlyCovered r y (q ⁻¹' {f y}) from h.to_isEvenlyCovered_preimage
  obtain ⟨hdisc, U, hyU, hU, hpre, H, hH⟩ := hq (f y)
  let V := f ⁻¹' U
  have hV : IsOpen V := hU.preimage hf
  have hr : Continuous r := continuous_snd.comp continuous_subtypeVal
  refine ⟨hdisc, V, hyU, hV, hV.preimage hr, ?_⟩
  let ι : {z : T // r z ∈ V} → (q ⁻¹' U) := fun z ↦
    ⟨z.val.val.1, by change q z.val.val.1 ∈ U; rw [z.val.property]; exact z.property⟩
  let j : V × (q ⁻¹' {f y}) → U × (q ⁻¹' {f y}) := fun z ↦
    (⟨f z.1.val, z.1.property⟩, z.2)
  let forward : {z : T // r z ∈ V} → V × (q ⁻¹' {f y}) := fun z ↦
    (⟨z.val.val.2, z.property⟩, (H (ι z)).2)
  let backward : V × (q ⁻¹' {f y}) → {z : T // r z ∈ V} := fun z ↦
    ⟨⟨((H.symm (j z)).val, z.1.val), by
      have he := hH (H.symm (j z))
      simpa [j] using he.symm⟩, z.1.property⟩
  refine ⟨{
    toFun := forward
    invFun := backward
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_
  }, ?_⟩
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · have he : j (forward z) = H (ι z) := by
        apply Prod.ext
        · apply Subtype.ext
          exact z.val.property.symm.trans (hH (ι z)).symm
        · rfl
      change (H.symm (j (forward z))).val = z.val.val.1
      rw [he, H.symm_apply_apply]
    · rfl
  · intro z
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · change (H (ι (backward z))).2 = z.2
      have he : ι (backward z) = H.symm (j z) := by
        apply Subtype.ext
        rfl
      rw [he, H.apply_symm_apply]
  · have hι : Continuous ι := by
      apply Continuous.subtype_mk
      exact continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)
    have hHc := H.continuous.comp hι
    exact (continuous_subtypeVal.comp continuous_subtypeVal).snd.subtype_mk _ |>.prodMk hHc.snd
  · have hj : Continuous j := by fun_prop
    have hHc := H.symm.continuous.comp hj
    have hfirst : Continuous (fun z ↦ (H.symm (j z)).val) := continuous_subtypeVal.comp hHc
    have hsecond : Continuous (fun z : V × (q ⁻¹' {f y}) ↦ z.1.val) :=
      continuous_subtypeVal.comp continuous_fst
    exact (hfirst.prodMk hsecond).subtype_mk _ |>.subtype_mk _
  · intro z
    rfl

/-- A continuous family of parametrizations by a compact space identifies
the pullback of a covering. The family itself is therefore a covering. -/
theorem isCoveringMap_of_fibre_coordinates
    {D F Y B : Type*} [TopologicalSpace D] [TopologicalSpace F]
    [TopologicalSpace Y] [TopologicalSpace B] [CompactSpace F] [T2Space Y]
    {q : D → B} (hq : IsCoveringMap q)
    {f : Y → B} (hf : Continuous f) {P : D × F → Y} (hp : Continuous P)
    (he : ∀ x w, f (P (x, w)) = q x) (hi : ∀ x, Injective (fun w ↦ P (x, w)))
    (hs : ∀ x y, f y = q x → ∃ w, P (x, w) = y) :
    IsCoveringMap P := by
  classical
  let T := {z : D × Y // q z.1 = f z.2}
  let k : T → F := fun z ↦ (hs z.val.1 z.val.2 z.property.symm).choose
  have hk (z : T) : P (z.val.1, k z) = z.val.2 :=
    (hs z.val.1 z.val.2 z.property.symm).choose_spec
  have hkcont : Continuous k := by
    apply continuous_of_isClosed_graph
    have hfirst : Continuous (fun z : T × F ↦ P (z.1.val.1, z.2)) := by
      apply hp.comp
      exact (continuous_fst.comp (continuous_subtypeVal.comp continuous_fst)).prodMk continuous_snd
    have hsecond : Continuous (fun z : T × F ↦ z.1.val.2) :=
      continuous_snd.comp (continuous_subtypeVal.comp continuous_fst)
    have hc := isClosed_eq hfirst hsecond
    convert hc using 1
    ext ⟨z, w⟩
    change k z = w ↔ P (z.val.1, w) = z.val.2
    constructor
    · rintro rfl
      exact hk z
    · intro hw
      exact (hi z.val.1 (hw.trans (hk z).symm)).symm
  let Tmap : D × F → T := fun z ↦ ⟨(z.1, P z), (he z.1 z.2).symm⟩
  let Tinv : T → D × F := fun z ↦ (z.val.1, k z)
  have hTmap : Continuous Tmap := by
    apply Continuous.subtype_mk
    exact continuous_fst.prodMk hp
  have hTinv : Continuous Tinv :=
    (continuous_fst.comp continuous_subtypeVal).prodMk hkcont
  let e : D × F ≃ₜ T := {
    toFun := Tmap
    invFun := Tinv
    left_inv := by
      intro ⟨x, w⟩
      apply Prod.ext
      · rfl
      · apply hi x
        exact hk (Tmap (x, w))
    right_inv := by
      intro z
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact hk z
    continuous_toFun := hTmap
    continuous_invFun := hTinv
  }
  have hc := (isCoveringMap_pullback hq hf).comp_homeomorph e
  exact hc

theorem isCoveringMap_id_prod {D X Y : Type*} [TopologicalSpace D] [TopologicalSpace X]
    [TopologicalSpace Y] {p : X → Y} (hp : IsCoveringMap p) :
    IsCoveringMap (fun z : D × X ↦ (z.1, p z.2)) := by
  let T := {z : X × (D × Y) // p z.1 = z.2.2}
  let e : D × X ≃ₜ T := {
    toFun := fun z ↦ ⟨(z.2, z.1, p z.2), rfl⟩
    invFun := fun z ↦ (z.val.2.1, z.val.1)
    left_inv := fun _ ↦ rfl
    right_inv := by
      rintro ⟨⟨x, d, y⟩, h⟩
      change p x = y at h
      subst y
      rfl
    continuous_toFun := by have := hp.continuous; fun_prop
    continuous_invFun := by fun_prop }
  exact (isCoveringMap_pullback hp (continuous_snd (X := D))).comp_homeomorph e

end ComplexGeometry
