module

public import ComplexGeometry.Topology.Homology.DegreeOne.Hurewicz
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Evaluation and pullback of characters given by endpoint differences
-/

@[expose] public section

open Function Set

namespace ComplexGeometry

universe u

variable {R : Type*} [AddCommGroup R]

variable {X : Type u} {E : Type*} [TopologicalSpace X] [TopologicalSpace E] {p : E → X}

/-- A character evaluated by a potential on the covering space. -/
def IsCoverPeriod (hp : IsCoveringMap p) (u : E → R) (L : FirstHomology X →+ R) : Prop :=
  ∀ (x : X) (e : p ⁻¹' {x}) (a : FundamentalGroup X x),
    L (hurewicz x a).toAdd = u (hp.monodromy a.asHom e).val - u e.val

namespace IsCoverPeriod

variable {hp : IsCoveringMap p} {u : E → R} {L : FirstHomology X →+ R}
  (h : IsCoverPeriod hp u L)

include h

theorem evaluate {x : X} (γ : Path x x) (Γ : C(unitInterval, E)) (he : p ∘ Γ = γ) :
    L (hurewicz x (.of (.mk γ))).toAdd = u (Γ 1) - u (Γ 0) := by
  let e : p ⁻¹' {x} := ⟨Γ 0, (congrFun he 0).trans γ.source⟩
  rw [h x e]
  exact congrArg (fun t ↦ u t - u (Γ 0)) (hp.monodromy_eq_apply_one (e := e) he rfl)

theorem loop_vanishes {Y D : Type*} [TopologicalSpace Y] [TopologicalSpace D]
    {q : D → Y} (hq : IsCoveringMap q) (hs : Surjective q) (f : C(Y, X))
    {g : D → E} (hg : Continuous g) (he : p ∘ g = f ∘ q)
    (hi : ∀ a b, q a = q b → u (g a) = u (g b)) (y : Y) (a : FundamentalGroup Y y) :
    L (hurewicz (f y) (FundamentalGroup.map f y a)).toAdd = 0 := by
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  have ha : FundamentalGroup.fromPath (.mk γ) = a := congrArg FundamentalGroup.fromPath hγ
  obtain ⟨d, hd⟩ := hs y
  obtain ⟨Γ, hΓ, _⟩ := hq.exists_path_lifts γ.toContinuousMap d (γ.source.trans hd.symm)
  have hmap : p ∘ g ∘ Γ = γ.map f.continuous := by
    funext t
    exact (congrFun he _).trans (congrArg f (congrFun hΓ t))
  have hm := h.evaluate (γ.map f.continuous) ⟨g ∘ Γ, hg.comp Γ.continuous⟩ hmap
  rw [← ha]
  refine hm.trans (sub_eq_zero.mpr (hi _ _ ?_))
  exact (congrFun hΓ 1).trans (γ.target.trans (γ.source.symm.trans (congrFun hΓ 0).symm))

theorem pullback_zero {Y : Type u} {D : Type*} [TopologicalSpace Y] [PathConnectedSpace Y]
    [TopologicalSpace D] {q : D → Y} (hq : IsCoveringMap q) (hs : Surjective q)
    (f : C(Y, X)) {g : D → E} (hg : Continuous g) (he : p ∘ g = f ∘ q)
    (hi : ∀ a b, q a = q b → u (g a) = u (g b)) :
    L.comp (FirstHomology.map f) = 0 := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  ext x
  obtain ⟨a, ha⟩ := (isAbelianization_hurewicz y).surjective (.ofAdd x)
  have hx : (hurewicz y a).toAdd = x := congrArg Multiplicative.toAdd ha
  rw [← hx, AddMonoidHom.comp_apply, hurewicz_map]
  exact h.loop_vanishes hq hs f hg he hi y a

end IsCoverPeriod

end ComplexGeometry
