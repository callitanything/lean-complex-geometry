module

public import ComplexGeometry.Sheaf.Period.Rational.RationalValue
import ComplexGeometry.Topology.FiberBundle.Parallel.LocalParallel
public import ComplexGeometry.Topology.FiberBundle.Parallel.ParallelFiberClasses

/-!
# The parallel family obtained from a section of the derived direct image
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

theorem rationalValue_add (a : U) (s t : S (constantImage p ℚ 1).obj U) :
    rationalValue p J a (s + t) = rationalValue p J a s + rationalValue p J a t := by
  obtain ⟨V, v, ha, z, hz⟩ := exists_local_project p J s a.val a.property
  obtain ⟨W, w, hb, y, hy⟩ := exists_local_project p J t a.val a.property
  let T : Opens B := V ⊓ W
  let aT : T := ⟨a.val, ha, hb⟩
  let z' := res _ (show Opens.comap p T ≤ Opens.comap p V from fun _ h ↦ h.1) z
  let y' := res _ (show Opens.comap p T ≤ Opens.comap p W from fun _ h ↦ h.2) y
  have hz' : project p J T z' = res _ (show T ≤ U from inf_le_left.trans v) s := by
    rw [project_res p J (show T ≤ V from inf_le_left), hz, res_res]
  have hy' : project p J T y' = res _ (show T ≤ U from inf_le_right.trans w) t := by
    rw [project_res p J (show T ≤ W from inf_le_right), hy, res_res]
  have hsum : project p J T (z' + y') = res _ (show T ≤ U from inf_le_left.trans v) (s + t) := by
    rw [map_add, hz', hy', map_add]
  rw [rationalValue_of_project p J (s + t) _ aT hsum,
    rationalValue_of_project p J s _ aT hz', rationalValue_of_project p J t _ aT hy', map_add]

theorem rationalValue_zero (a : U) : rationalValue p J a 0 = 0 := by
  have h := rationalValue_project p J a (0 : S (firstCycles J).obj (Opens.comap p U))
  simpa using h

theorem rationalValue_mem_parallelFiberClasses (s : S (constantImage p ℚ 1).obj U) :
    (fun a : U ↦ rationalValue p J a s) ∈ parallelFiberClasses p U 1 := by
  apply mem_parallelFiberClasses_of_locally_restrictToFibers
  intro b
  obtain ⟨V, e, hb, z, hz⟩ := exists_local_project p J s b.val b.property
  refine ⟨V, e, hb, tubeClass p J V z, ?_⟩
  intro a
  exact (rationalValue_of_project p J s e a hz).symm

/-- Restriction of sections of the higher direct image to parallel families. -/
def rationalFiberValues (U : Opens B) :
    S (constantImage p ℚ 1).obj U →+ parallelFiberClasses p U 1 where
  toFun s := ⟨fun a ↦ rationalValue p J a s, rationalValue_mem_parallelFiberClasses p J s⟩
  map_zero' := by
    ext a
    exact rationalValue_zero p J a
  map_add' s t := by
    ext a
    exact rationalValue_add p J a s t

end DirectImage

end ComplexGeometry
