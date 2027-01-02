module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Covering.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Prescribing a lift in a chosen component

Transitivity on the fiber suffices to change the starting value of a lift.
-/

public section

open Function Set

namespace ComplexGeometry

variable {G P M X : Type*} [Group G] [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace X] [ConnectedSpace X] [MulAction G P] [ContinuousConstSMul G P]
  {p : P → M} {f : X → M}

/-- A single lift suffices even when the total space is disconnected. -/
theorem existsUnique_lift_to_component (hp : IsCoveringMap p)
    (hact : ∀ (g : G) z, p (g • z) = p z)
    (htrans : ∀ z w, p z = p w → ∃ g : G, g • z = w)
    (hlift : ∃ v : X → P, Continuous v ∧ p ∘ v = f)
    (a : P) (x : X) (y : connectedComponent a) (h : p y.val = f x) :
    ∃! u : X → connectedComponent a, Continuous u ∧
      (fun z ↦ p z.val) ∘ u = f ∧ u x = y := by
  obtain ⟨v, hv, hvf⟩ := hlift
  have hvx : p (v x) = p y.val := (congrFun hvf x).trans h.symm
  obtain ⟨g, hg⟩ := htrans (v x) y.val hvx
  let w : X → P := fun z ↦ g • v z
  have hw : Continuous w := (continuous_const_smul g).comp hv
  have hwx : w x = y.val := hg
  have hmem (z : X) : w z ∈ connectedComponent a := by
    have hz : z ∈ connectedComponent x := by simp
    have hzw := hw.mapsTo_connectedComponent x hz
    rw [hwx, ← connectedComponent_eq y.property] at hzw
    exact hzw
  let u : X → connectedComponent a := fun z ↦ ⟨w z, hmem z⟩
  have hu : Continuous u := hw.subtype_mk _
  have hup : (fun z : connectedComponent a ↦ p z.val) ∘ u = f := by
    funext z
    change p (g • v z) = f z
    rw [hact]
    exact congrFun hvf z
  have hux : u x = y := Subtype.ext hwx
  refine ⟨u, ⟨hu, hup, hux⟩, ?_⟩
  intro u' hu'
  have he : (Subtype.val : connectedComponent a → P) ∘ u' = Subtype.val ∘ u := by
    apply hp.eq_of_comp_eq (continuous_subtypeVal.comp hu'.1) (continuous_subtypeVal.comp hu) ?_ x
    · exact congrArg Subtype.val (hu'.2.2.trans hux.symm)
    · funext z
      exact (congrFun hu'.2.1 z).trans (congrFun hup z).symm
  funext z
  exact Subtype.ext (congrFun he z)

end ComplexGeometry
