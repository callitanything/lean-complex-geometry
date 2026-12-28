module

public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Equivalence of universal covers and their deck actions
-/

public section

open Function

namespace ComplexGeometry

variable {U V X Y : Type*} [TopologicalSpace U] [TopologicalSpace V]
  [TopologicalSpace X] [TopologicalSpace Y] {p : U → X} {q : V → Y}

theorem exists_universal_cover_equivalence [LocallyPathConnectedSpace U]
    [LocallyPathConnectedSpace V] [SimplyConnectedSpace U] [SimplyConnectedSpace V]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (e : X ≃ₜ Y)
    {u : U} {v : V} (he : q v = e (p u)) :
    ∃ f : U ≃ₜ V, f u = v ∧ q ∘ f = e ∘ p := by
  let P : C(U, Y) := e.toContinuousMap.comp ⟨p, hp.continuous⟩
  let Q : C(V, X) := e.symm.toContinuousMap.comp ⟨q, hq.continuous⟩
  obtain ⟨F, hF, _⟩ := hq.existsUnique_continuousMap_lifts P u v he
  have he' : p u = Q v := by simp [Q, he]
  obtain ⟨G, hG, _⟩ := hp.existsUnique_continuousMap_lifts Q v u he'
  have hGF : G ∘ F = id := by
    refine hp.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id ?_ u ?_
    · funext z
      calc
        p (G (F z)) = e.symm (q (F z)) := congrFun hG.2 (F z)
        _ = e.symm (e (p z)) := congrArg e.symm (congrFun hF.2 z)
        _ = p z := e.left_inv _
    · simpa only [comp_apply, id_eq, hF.1] using hG.1
  have hFG : F ∘ G = id := by
    refine hq.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id ?_ v ?_
    · funext z
      calc
        q (F (G z)) = e (p (G z)) := congrFun hF.2 (G z)
        _ = e (e.symm (q z)) := congrArg e (congrFun hG.2 z)
        _ = q z := e.right_inv _
    · simpa only [comp_apply, id_eq, hG.1] using hF.1
  let H : U ≃ₜ V :=
    { toFun := F
      invFun := G
      left_inv := fun z ↦ congrFun hGF z
      right_inv := fun z ↦ congrFun hFG z
      continuous_toFun := F.continuous
      continuous_invFun := G.continuous }
  exact ⟨H, hF.1, hF.2⟩

theorem exists_deck_equivalence_of_conjugacy
    (e : X ≃ₜ Y) (f : U ≃ₜ V) (he : q ∘ f = e ∘ p) :
    ∃ i : deck p ≃* deck q, ∀ g : deck p, ∀ x : U, f (g • x) = i g • f x := by
  have hq (z : V) : q z = e (p (f.symm z)) := by
    have h := congrFun he (f.symm z)
    simpa using h
  have hp (z : U) : p z = e.symm (q (f z)) := by
    have h : q (f z) = e (p z) := congrFun he z
    rw [h]
    exact (e.left_inv _).symm
  let forward (g : deck p) : deck q :=
    ⟨f.symm.trans ((g : U ≃ₜ U).trans f), by
      funext z
      change q (f ((g : U ≃ₜ U) (f.symm z))) = q z
      calc
        q (f ((g : U ≃ₜ U) (f.symm z))) = e (p ((g : U ≃ₜ U) (f.symm z))) :=
          congrFun he _
        _ = e (p (f.symm z)) := congrArg e (congrFun g.property _)
        _ = q z := (hq z).symm⟩
  let backward (g : deck q) : deck p :=
    ⟨f.trans ((g : V ≃ₜ V).trans f.symm), by
      funext z
      change p (f.symm ((g : V ≃ₜ V) (f z))) = p z
      calc
        p (f.symm ((g : V ≃ₜ V) (f z))) =
            e.symm (q (f (f.symm ((g : V ≃ₜ V) (f z))))) := hp _
        _ = e.symm (q ((g : V ≃ₜ V) (f z))) := by simp
        _ = e.symm (q (f z)) := congrArg e.symm (congrFun g.property _)
        _ = p z := (hp z).symm⟩
  let i : deck p ≃* deck q :=
    { toFun := forward
      invFun := backward
      left_inv := by
        intro g
        apply Subtype.ext
        apply Homeomorph.ext
        intro z
        simp [forward, backward]
      right_inv := by
        intro g
        apply Subtype.ext
        apply Homeomorph.ext
        intro z
        simp [forward, backward]
      map_mul' := by
        intro g h
        apply Subtype.ext
        apply Homeomorph.ext
        intro z
        simp [forward] }
  refine ⟨i, ?_⟩
  intro g x
  change f ((g : U ≃ₜ U) x) = f ((g : U ≃ₜ U) (f.symm (f x)))
  simp

end ComplexGeometry
