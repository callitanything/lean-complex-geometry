module

public import ComplexGeometry.Surfaces.TranslationProjection

/-!
# Local inverses for the projection to a translation quotient of the complex line
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

theorem exists_translationProjection_lifts (L : Submodule ℤ ℂ) [DiscreteTopology L] :
    let T := AddAction.orbitRel.Quotient L ℂ
    ∃ (U : T → Opens T) (_ : ∀ i, i ∈ U i) (_ : iSup U = ⊤) (g : ∀ i, U i → ℂ),
      (∀ i, Continuous (g i)) ∧
      ∀ (i : T) (x : U i), translationProjection L (g i x) = x.val := by
  have hq : ∀ i : AddAction.orbitRel.Quotient L ℂ, ∃ x : ℂ, translationProjection L x = i := by
    intro i
    induction i using Quotient.inductionOn with
    | _ x => exact ⟨x, rfl⟩
  choose x hx using hq
  choose e he heq using fun i ↦ (isCoveringMap_translationProjection L).isLocalHomeomorph (x i)
  let U : AddAction.orbitRel.Quotient L ℂ → Opens _ := fun i ↦ ⟨(e i).target, (e i).open_target⟩
  have hU : ∀ i, i ∈ U i := by
    intro i
    change i ∈ (e i).target
    have hh := (e i).map_source (he i)
    simpa only [← heq i, hx i] using hh
  refine ⟨U, hU, top_unique (fun i _ ↦ Opens.mem_iSup.mpr ⟨i, hU i⟩),
    fun i y ↦ (e i).symm y.val, ?_, ?_⟩
  · intro i
    exact (e i).continuousOn_invFun.domRestrict
  · intro i y
    rw [heq i]
    exact (e i).right_inv y.property

end ComplexGeometry
