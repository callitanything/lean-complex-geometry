module

public import ComplexGeometry.Topology.Covering.Deck.LiftedDeck
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Covering.Quotient
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Preferred local lifts and the corresponding group elements

The coordinate of a point in the covering is the element taking
the preferred lift to that point. It is locally constant wherever
the chosen lift is defined.
-/

@[expose] public noncomputable section

open Function Set Filter TopologicalSpace
open scoped Topology

namespace ComplexGeometry

structure CoverBranches {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    (p : T → X) (G : Type*) [Group G] [MulAction G T] where
  quotient : IsQuotientCoveringMap p G
  domain : X → Opens X
  mem : ∀ x, x ∈ domain x
  lift : X → X → T
  continuous : ∀ i x, x ∈ domain i → ContinuousAt (lift i) x
  right : ∀ i x, x ∈ domain i → p (lift i x) = x

namespace CoverBranches

variable {T X G : Type*} [TopologicalSpace T] [TopologicalSpace X]
  [Group G] [MulAction G T] {p : T → X}

def ofQuotient (hp : IsQuotientCoveringMap p G) : CoverBranches p G := by
  let h := hp.isCoveringMap.isLocalHomeomorph
  let s := fun x ↦ (hp.surjective x).choose
  let e := fun x ↦ h.localInverseAt (s x)
  refine ⟨hp,fun x ↦ ⟨(e x).source,(e x).open_source⟩,fun x ↦ ?_,fun x ↦ e x,
    fun i _ hx ↦ (e i).continuousAt hx, fun _ _ hx ↦ h.apply_localInverseAt_of_mem hx⟩
  have hr : p (s x) = x := (hp.surjective x).choose_spec
  have he : p (s x) ∈ (e x).source := h.apply_self_mem_localInverseAt_source
  rwa [hr] at he

variable (D : CoverBranches p G)

open Classical in
def coord (i : X) (z : T) : G :=
  if h : p z ∈ D.domain i then
    (existsUnique_smul_of_quotient D.quotient _ _ (D.right i _ h)).choose else 1

variable {i j x : X} {z : T}

theorem coord_smul (h : p z ∈ D.domain i) :
    D.coord i z • D.lift i (p z) = z := by
  rw [coord,dite_eq_left h]
  exact (existsUnique_smul_of_quotient D.quotient _ _ (D.right i _ h)).choose_spec.1

theorem coord_eq (h : p z ∈ D.domain i) {g : G} (hg : g • D.lift i (p z) = z) :
    D.coord i z = g :=
  D.quotient.isCancelSMul.right_cancel' _ _ _ ((D.coord_smul h).trans hg.symm)

theorem coord_action (h : p z ∈ D.domain i) (a : G) :
    D.coord i (a • z) = a * D.coord i z := by
  apply D.coord_eq (by rwa [D.quotient.map_smul])
  rw [D.quotient.map_smul,mul_smul,D.coord_smul h]

theorem eventually_coord (h : p z ∈ D.domain i) :
    ∀ᶠ w in 𝓝 z, D.coord i w = D.coord i z := by
  let f := fun w ↦ D.coord i z • D.lift i (p w)
  have hc : ContinuousAt f z := (D.quotient.continuous_const_smul _).continuousAt.comp
    ((D.continuous _ _ h).comp D.quotient.continuous.continuousAt)
  let q := D.quotient.isCoveringMap.isLocalHomeomorph
  have ht := (q.localInverseAt z).open_target.mem_nhds q.self_mem_localInverseAt_target
  have hf : f z = z := D.coord_smul h
  have ht' : ∀ᶠ w in 𝓝 z, f w ∈ (q.localInverseAt z).target :=
    hc.preimage_mem_nhds (by rw [hf]; exact ht)
  filter_upwards [D.quotient.continuous.continuousAt.preimage_mem_nhds
    ((D.domain i).isOpen.mem_nhds h),ht',ht] with w hw hw' hw''
  apply D.coord_eq hw
  apply q.injOn_localInverseAt_target hw' hw''
  exact (D.quotient.map_smul _).trans (D.right i (p w) hw)

def change (i j x : X) : G := D.coord i (D.lift j x)

theorem change_smul (hi : x ∈ D.domain i) (hj : x ∈ D.domain j) :
    D.change i j x • D.lift i x = D.lift j x := by
  have h := D.coord_smul (z := D.lift j x) (by rwa [D.right j x hj] : p _ ∈ D.domain i)
  rw [D.right j x hj] at h
  exact h

theorem coord_change (hi : p z ∈ D.domain i) (hj : p z ∈ D.domain j) :
    D.coord i z = D.coord j z * D.change i j (p z) := by
  apply D.coord_eq hi
  rw [mul_smul, D.change_smul hi hj, D.coord_smul hj]

theorem change_self (hi : x ∈ D.domain i) : D.change i i x = 1 :=
  D.quotient.isCancelSMul.right_cancel' _ _ _ ((D.change_smul hi hi).trans (one_smul _ _).symm)

theorem change_comp {k : X} (hi : x ∈ D.domain i) (hj : x ∈ D.domain j)
    (hk : x ∈ D.domain k) : D.change i k x = D.change j k x * D.change i j x := by
  apply D.quotient.isCancelSMul.right_cancel' _ _ (D.lift i x)
  rw [mul_smul, D.change_smul hi hj, D.change_smul hi hk, D.change_smul hj hk]

theorem eventually_change (hi : x ∈ D.domain i) (hj : x ∈ D.domain j) :
    ∀ᶠ y in 𝓝 x, D.change i j y = D.change i j x :=
  (D.continuous _ _ hj).eventually
    (D.eventually_coord (i := i) (z := D.lift j x) (by rwa [D.right j x hj]))

end CoverBranches

end ComplexGeometry
