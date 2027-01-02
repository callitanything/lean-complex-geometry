module

import ComplexGeometry.Sheaf.DirectImage.Local.LocalCycleValue
public import ComplexGeometry.Fibration.Tube.Comparison.TubeCycle
public import ComplexGeometry.Sheaf.DirectImage.Projection.ProjectionSections

/-!
# Fiber values of a section of the first rational higher direct image
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

namespace DirectImage

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [StronglyLocallyContractibleSpace X]
  (p : C(X, B)) (J : InjectiveResolution (GX (TopCat.of X) ℚ))
  {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

theorem exists_rationalValue (s : S (constantImage p ℚ 1).obj U) (a : U) :
    ∃ u : RationalCohomology ↥(p ⁻¹' {a.val}) 1,
      ∀ (W : Opens B) (e : W ≤ U) (ha : a.val ∈ W)
        (z : S (firstCycles J).obj (Opens.comap p W)),
        project p J W z = res _ e s → cycleAt p J (U := W) ⟨a.val, ha⟩ z = u := by
  obtain ⟨V, e, ha, z, hz⟩ := exists_local_project p J s a.val a.property
  refine ⟨cycleAt p J (U := V) ⟨a.val, ha⟩ z, ?_⟩
  intro W w hw z' hz'
  exact cycleAt_eq_of_local_project p J s w e hz' hz a.val hw ha

def rationalValue (a : U) (s : S (constantImage p ℚ 1).obj U) :
    RationalCohomology ↥(p ⁻¹' {a.val}) 1 :=
  (exists_rationalValue p J s a).choose

theorem rationalValue_of_project (s : S (constantImage p ℚ 1).obj U)
    (e : V ≤ U) (a : V) {z : S (firstCycles J).obj (Opens.comap p V)}
    (hz : project p J V z = res _ e s) :
    rationalValue p J (U := U) ⟨a.val, e a.property⟩ s = cycleAt p J a z := by
  exact ((exists_rationalValue p J s ⟨a.val, e a.property⟩).choose_spec V e a.property z hz).symm

theorem rationalValue_project (a : U) (z : S (firstCycles J).obj (Opens.comap p U)) :
    rationalValue p J a (project p J U z) = cycleAt p J a z := by
  apply rationalValue_of_project p J (project p J U z) (le_refl U) a
  simp

theorem rationalValue_res (s : S (constantImage p ℚ 1).obj U) (e : V ≤ U) (a : V) :
    rationalValue p J a (res _ e s) = rationalValue p J (U := U) ⟨a.val, e a.property⟩ s := by
  obtain ⟨W, w, ha, z, hz⟩ := exists_local_project p J (res _ e s) a.val a.property
  have hz' : project p J W z = res _ (w.trans e) s := by
    rw [hz, res_res]
  calc
    rationalValue p J a (res _ e s) = cycleAt p J (U := W) ⟨a.val, ha⟩ z :=
      rationalValue_of_project p J (res _ e s) w ⟨a.val, ha⟩ hz
    _ = rationalValue p J (U := U) ⟨a.val, e a.property⟩ s :=
      (rationalValue_of_project p J s (w.trans e) ⟨a.val, ha⟩ hz').symm

end DirectImage

end ComplexGeometry
