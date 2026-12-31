module

public import ANNS.ChapterI.ConnectedCovering

/-! # Connected coverings of simply connected spaces -/

public section

open Function

namespace ComplexGeometry

/-- A connected covering of a simply connected locally path-connected space is a homeomorphism. -/
theorem exists_homeomorph_of_connected_cover {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [ConnectedSpace Y] [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]
    {p : Y → Z} (hp : IsCoveringMap p) (y : Y) :
    ∃ e : Z ≃ₜ Y, p ∘ e = id := by
  obtain ⟨f, ⟨hf0,hf⟩, _⟩ := hp.existsUnique_continuousMap_lifts
    (ContinuousMap.id Z) (p y) y rfl
  have hfp : f ∘ p = id := by
    refine hp.eq_of_comp_eq (f.continuous.comp hp.continuous) continuous_id ?_ y ?_
    · funext z
      exact congrFun hf (p z)
    · exact hf0
  let e : Z ≃ₜ Y :=
    { toFun := f
      invFun := p
      left_inv := fun z ↦ congrFun hf z
      right_inv := fun z ↦ congrFun hfp z
      continuous_toFun := f.continuous
      continuous_invFun := hp.continuous }
  exact ⟨e, hf⟩

/-- A simply connected target identifies a component of a common covering source. -/
theorem exists_covering_from_common_source {Y X Z : Type*}
    [TopologicalSpace Y] [TopologicalSpace X] [TopologicalSpace Z]
    [ConnectedSpace X] [LocallyPathConnectedSpace X]
    [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]
    {p : Y → X} {f : Y → Z} (hp : IsCoveringMap p) (hf : IsCoveringMap f) (a : Y) :
    ∃ e : Z ≃ₜ connectedComponent a,
      (fun x : connectedComponent a ↦ f x.val) ∘ e = id ∧
      IsCoveringMap ((fun x : connectedComponent a ↦ p x.val) ∘ e) ∧
      Surjective ((fun x : connectedComponent a ↦ p x.val) ∘ e) := by
  obtain ⟨hfc, _, hconn⟩ := ANNS.ConnectedCovering.lemma_7_28 hf a
  let : ConnectedSpace (connectedComponent a) := hconn
  let a' : connectedComponent a := ⟨a, mem_connectedComponent⟩
  obtain ⟨e,he⟩ := exists_homeomorph_of_connected_cover hfc a'
  obtain ⟨hpc,hps,_⟩ := ANNS.ConnectedCovering.lemma_7_28 hp a
  exact ⟨e,he,hpc.comp_homeomorph e,hps.comp e.surjective⟩


end ComplexGeometry
