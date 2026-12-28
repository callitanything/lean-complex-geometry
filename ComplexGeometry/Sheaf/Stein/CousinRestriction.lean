module

public import ComplexGeometry.Sheaf.Open.Restriction.ResolutionRestriction
public import Oka.CechColumns

/-!
# Correcting local primitives by a two-open Cousin decomposition
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite
open Oka Oka.AnalyticSheaf Oka.Grauert Oka.Transfer Oka.Grauert.Resolution

variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
  {A : SheafOfModules.{0} R} (J : InjectiveResolution A)
  {U V W P Q : Opens X} {n : ℕ}

open Oka.Cartan

set_option backward.isDefEq.respectTransparency false in
private theorem gluePrimitives {x : Sec (term J (n+1)) (U ⊔ V)}
    {a : Sec (term J n) U} {b : Sec (term J n) V}
    (ha : action (d J n) _ a = rst _ le_sup_left x)
    (hb : action (d J n) _ b = rst _ le_sup_right x)
    (he : rst _ (inf_le_left (b := V)) a = rst _ inf_le_right b) :
    ∃ y, action (d J n) _ y = x := by
  obtain ⟨y,hy,hz⟩ := glue_two (under (term J n)) a b he
  change rst (term J n) le_sup_left y = a at hy
  change rst (term J n) le_sup_right y = b at hz
  refine ⟨y,eq_two (under (term J (n+1))) _ _ ?_ ?_⟩
  · change rst _ le_sup_left (action _ _ _) = rst _ (le_sup_left (b := V)) x
    rw [← action_res,hy,ha]
  · change rst _ le_sup_right (action _ _ _) = rst _ (le_sup_right (a := U)) x
    rw [← action_res,hz,hb]

set_option backward.isDefEq.respectTransparency false in
theorem exactAfter_zero_of_splits (i : P ≤ U) (j : Q ≤ V)
    (hU : ExactOn J U 0) (hV : ExactOn J V 0) (hs : SplitsOnSmallerPair A i j) :
    ExactAfter J (sup_le_sup i j) 0 := by
  intro x hx
  obtain ⟨a,ha⟩ := hU (rst _ le_sup_left x) (by rw [action_res,hx,rst_zero])
  obtain ⟨b,hb⟩ := hV (rst _ le_sup_right x) (by rw [action_res,hx,rst_zero])
  obtain ⟨s,he⟩ := Cech.inc_of_cycle J 0 (U := U ⊓ V)
    (rst _ inf_le_left a - rst _ inf_le_right b) (by
      rw [map_sub,action_res,action_res,ha,hb,rst_rst,rst_rst,sub_self])
  obtain ⟨u,v,hu⟩ := hs s
  change rst (syz J 0) (inf_le_inf i j) s =
    rst (syz J 0) inf_le_left u - rst (syz J 0) inf_le_right v at hu
  let a' := rst _ i a - action (inc J 0) P u
  let b' := rst _ j b - action (inc J 0) Q v
  apply gluePrimitives J (n := 0) (a := a') (b := b')
  · unfold a'
    rw [map_sub,action_res,action_null (inc_d J 0),sub_zero,ha,rst_rst,rst_rst]
  · unfold b'
    rw [map_sub,action_res,action_null (inc_d J 0),sub_zero,hb,rst_rst,rst_rst]
  · have ht := congrArg (action (inc J 0) (P ⊓ Q)) hu
    rw [action_res,he,moduleRestrict_sub,rst_rst,rst_rst,map_sub,action_res,action_res] at ht
    unfold a' b'
    rw [moduleRestrict_sub,moduleRestrict_sub,rst_rst,rst_rst]
    exact sub_eq_sub_iff_sub_eq_sub.mp ht

end ComplexGeometry
