module

public import ComplexGeometry.Sheaf.Period.Exponential.LocallyConstantPrimitive
public import ANNS.ChapterII.CechComparisonInduction
public import ANNS.ChapterII.TransitionEdges
public import ComplexGeometry.Sheaf.Period.Exponential.TransitionValue

/-!
# Identical cohomology classes from a locally constant change of lifts
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open ANNS.ChapterII

namespace ComplexGeometry

variable {X : TopCat.{0}} {P : Type} [AddCommGroup P] {ι : Type} {U : ι → Opens X}

set_option backward.isDefEq.respectTransparency false in
theorem transitionClass_eq_of_coboundary (hu : iSup U = ⊤)
    (z w : A (GX X P) U 1) (hz : d (GX X P) U 1 z = 0) (hw : d (GX X P) U 1 w = 0)
    (g : ∀ i, U i → P) (hg : ∀ i, IsLocallyConstant (g i))
    (h : ∀ (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j),
      g j ⟨x, hj⟩ - g i ⟨x, hi⟩ = Transition.value z i j x - Transition.value w i j x) :
    kappa (GX X P) 1 hu (cl z hz) = kappa (GX X P) 1 hu (cl w hw) := by
  have hzw : d (GX X P) U 1 (z - w) = 0 := by rw [map_sub, hz, hw, sub_self]
  have hp : ∃ v : A (GX X P) U 0, d (GX X P) U 0 v = z - w := by
    apply exists_primitive_of_locallyConstant (z := z - w) g hg
    intro V i j hi hj x
    rw [h i j x.val (hi x.property) (hj x.property)]
    rw [Transition.value_edge z i j hi hj x, Transition.value_edge w i j hi hj x]
    simp only [edge, part]
    rfl
  have hc : cl (z - w) hzw = 0 := (cl_zero_iff _ _).2 hp
  have hd : cl z hz = cl w hw := sub_eq_zero.mp ((cl_sub _ _ hz hw).symm.trans hc)
  exact congrArg (kappa (GX X P) 1 hu) hd

end ComplexGeometry
