module

import ComplexGeometry.Topology.Covering.Lift.LiftTower
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Covering.Quotient

/-!
# The subgroup of a universal covering through an intermediate cover
-/

public section

open Function

namespace ComplexGeometry

theorem exists_subgroup_quotient_lift {X Y Z G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [Group G] [MulAction G X] [ContinuousConstSMul G X]
    [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [PathConnectedSpace Y]
    {p : X → Z} {π : Y → Z} (hp : IsQuotientCoveringMap p G) (hπ : IsCoveringMap π)
    (hf : ∀ z, Finite {y // π y = z}) :
    ∃ (q : X → Y) (K : Subgroup G), K.FiniteIndex ∧ IsQuotientCoveringMap q K ∧
      π ∘ q = p ∧ ∀ x : X, K.index = Nat.card {y // π y = p x} := by
  classical
  obtain ⟨q, hq, he⟩ := exists_quotient_lift_of_covering hp.isCoveringMap hp.surjective hπ
  let K : Subgroup G := {
    carrier := {g | ∀ x, q (g • x) = q x}
    one_mem' := by simp
    mul_mem' := by
      intro a b ha hb x
      rw [mul_smul, ha, hb]
    inv_mem' := by
      intro a ha x
      have hh := ha (a⁻¹ • x)
      simpa [smul_inv_smul] using hh.symm }
  have hone (g : G) (x : X) (hx : q (g • x) = q x) : g ∈ K := by
    have hcomp : π ∘ (q ∘ fun z ↦ g • z) = π ∘ q := by
      funext z
      change π (q (g • z)) = π (q z)
      rw [show π (q (g • z)) = p (g • z) from congrFun he _,
        show π (q z) = p z from congrFun he _]
      exact hp.map_smul g
    have hh := hπ.eq_of_comp_eq (hq.continuous.comp (continuous_const_smul g)) hq.continuous
      hcomp x hx
    intro z
    exact congrFun hh z
  let : IsCancelSMul G X := hp.isCancelSMul
  let : ContinuousConstSMul K X := ⟨fun g ↦ continuous_const_smul (g : G)⟩
  have hqK : IsQuotientCoveringMap q K := by
    apply (isQuotientCoveringMap_iff_isCoveringMap_and q K).2
    refine ⟨hq.isCoveringMap, hq.surjective, inferInstance, inferInstance, ?_⟩
    intro x y
    constructor
    · intro hxy
      have hp' : p x = p y := by
        exact (congrFun he x).symm.trans ((congrArg π hxy).trans (congrFun he y))
      obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp hp'
      have hgK : g ∈ K := hone g y ((congrArg q hg).trans hxy)
      exact ⟨⟨g, hgK⟩, hg⟩
    · rintro ⟨g, rfl⟩
      exact g.property _
  have hcard (x : X) : K.index = Nat.card {y // π y = p x} := by
    let φ : G → {y // π y = p x} := fun g ↦
      ⟨q (g⁻¹ • x), (congrFun he _).trans (hp.map_smul g⁻¹)⟩
    have hrel (g h : G) : g⁻¹ * h ∈ K ↔ q (g⁻¹ • x) = q (h⁻¹ • x) := by
      constructor
      · intro hk
        have hh := hk (h⁻¹ • x)
        simpa [mul_smul] using hh
      · intro hh
        apply hone _ (h⁻¹ • x)
        simpa [mul_smul] using hh
    let F : G ⧸ K → {y // π y = p x} := Quotient.lift φ (by
      intro g h hh
      apply Subtype.ext
      exact (hrel g h).mp (QuotientGroup.leftRel_apply.mp hh))
    have hF : Bijective F := by
      constructor
      · intro a b hab
        induction a using Quotient.inductionOn with
        | _ g =>
          induction b using Quotient.inductionOn with
          | _ h =>
            apply Quotient.sound
            apply QuotientGroup.leftRel_apply.mpr
            apply (hrel g h).mpr
            exact congrArg Subtype.val hab
      · intro y
        obtain ⟨z, hz⟩ := hq.surjective y.val
        have hp' : p z = p x := (congrFun he z).symm.trans ((congrArg π hz).trans y.property)
        obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp hp'
        refine ⟨Quotient.mk _ g⁻¹, ?_⟩
        apply Subtype.ext
        change q ((g⁻¹)⁻¹ • x) = y.val
        change g • x = z at hg
        rw [inv_inv, hg, hz]
    change Nat.card (G ⧸ K) = _
    exact Nat.card_congr (Equiv.ofBijective F hF)
  have hfinite : K.FiniteIndex := by
    let x : X := Classical.choice (inferInstance : Nonempty X)
    have hpos : Nat.card {y // π y = p x} ≠ 0 :=
      Nat.card_ne_zero.mpr ⟨⟨⟨q x, congrFun he x⟩⟩, hf _⟩
    exact ⟨by rw [hcard x]; exact hpos⟩
  exact ⟨q, K, hfinite, hqK, he, hcard⟩

end ComplexGeometry
