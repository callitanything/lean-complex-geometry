module

public import ComplexGeometry.Fibration.Tube.Comparison.TubeCycle
public import ComplexGeometry.Sheaf.DirectImage.Projection.ProjectionSections

/-!
# Independence of the cycle lifting a local section
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

namespace DirectImage

set_option backward.isDefEq.respectTransparency false

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [StronglyLocallyContractibleSpace X]
  (p : C(X, B)) (J : InjectiveResolution (GX (TopCat.of X) ℚ))
  {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext
attribute [local instance] paracompact_open

theorem cycleAt_eq_zero_of_project_eq_zero (a : U)
    (z : S (firstCycles J).obj (Opens.comap p U)) (hz : project p J U z = 0) :
    cycleAt p J a z = 0 := by
  obtain ⟨V, e, ha, t, ht⟩ := boundary_of_project_zero p J z hz a.val a.property
  let a' : V := ⟨a.val, ha⟩
  have hz' := (rationalOpenClass_eq_zero_iff J (locallyContractible_open (Opens.comap p V))
    (res _ (show Opens.comap p V ≤ Opens.comap p U from fun _ h ↦ e h) z)).mpr ⟨t, ht⟩
  rw [← cycleAt_res p J e a' z]
  change RationalCohomology.pullback (inclusionInTube p a') 1
    (rationalOpenClass J (locallyContractible_open (Opens.comap p V)) (res _ _ z)) = 0
  rw [hz']
  exact map_zero _

theorem cycleAt_eq_of_project_eq (a : U)
    {z w : S (firstCycles J).obj (Opens.comap p U)} (hz : project p J U z = project p J U w) :
    cycleAt p J a z = cycleAt p J a w := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply cycleAt_eq_zero_of_project_eq_zero p J a
  rw [map_sub, hz, sub_self]

theorem cycleAt_eq_of_local_project {W : Opens B}
    (s : S (constantImage p ℚ 1).obj U) (v : V ≤ U) (w : W ≤ U)
    {z : S (firstCycles J).obj (Opens.comap p V)}
    {z' : S (firstCycles J).obj (Opens.comap p W)}
    (hz : project p J V z = res _ v s) (hz' : project p J W z' = res _ w s)
    (a : B) (ha : a ∈ V) (ha' : a ∈ W) :
    cycleAt p J (U := V) ⟨a, ha⟩ z = cycleAt p J (U := W) ⟨a, ha'⟩ z' := by
  let T : Opens B := V ⊓ W
  let aT : T := ⟨a, ⟨ha, ha'⟩⟩
  have he : project p J T
      (res _ (show Opens.comap p T ≤ Opens.comap p V from fun _ h ↦ h.1) z) =
      project p J T (res _ (show Opens.comap p T ≤ Opens.comap p W from fun _ h ↦ h.2) z') := by
    rw [project_res p J (show T ≤ V from inf_le_left) z,
      project_res p J (show T ≤ W from inf_le_right) z', hz, hz', res_res, res_res]
  have hh := cycleAt_eq_of_project_eq p J aT he
  rw [cycleAt_res p J (show T ≤ V from inf_le_left),
    cycleAt_res p J (show T ≤ W from inf_le_right)] at hh
  exact hh

end DirectImage

end ComplexGeometry
