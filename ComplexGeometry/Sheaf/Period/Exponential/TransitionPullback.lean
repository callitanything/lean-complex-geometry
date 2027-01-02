module

import ComplexGeometry.Sheaf.Period.Exponential.TransitionCoboundary
public import ANNS.ChapterII.CechBaseSingular
public import ANNS.ChapterII.TransitionEdges
import ComplexGeometry.Sheaf.Period.Exponential.TransitionValue

/-!
# A local criterion for pulling back a class with constant coefficients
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

variable {X Y : TopCat.{0}} {P : Type} [AddCommGroup P] {ι κ η : Type}
  {U : ι → Opens X} {V : κ → Opens Y} {W : η → Opens Y} (f : Y ⟶ X)

set_option backward.isDefEq.respectTransparency false in
theorem pullConstant_eq_of_transition (hu : iSup U = ⊤) (hv : iSup V = ⊤) (hw : iSup W = ⊤)
    (r : Refinement (BaseMap.family f U) W) (s : Refinement V W)
    (z : A (GX X P) U 1) (t : A (GX Y P) V 1)
    (hz : d (GX X P) U 1 z = 0) (ht : d (GX Y P) V 1 t = 0)
    (g : ∀ i, W i → P) (hg : ∀ i, IsLocallyConstant (g i))
    (h : ∀ (i j : η) (y : Y) (hi : y ∈ W i) (hj : y ∈ W j),
      g j ⟨y, hj⟩ - g i ⟨y, hi⟩ =
        Transition.value z (r.index i) (r.index j) (f y) -
          Transition.value t (s.index i) (s.index j) y) :
    BaseMap.pullConstant f P 1 (kappa (GX X P) 1 hu (cl z hz)) =
      kappa (GX Y P) 1 hv (cl t ht) := by
  change BaseMap.pullSheaf f (BaseMap.constant f P) 1
      (kappa (GX X P) 1 hu (cl z hz)) = _
  rw [BaseMap.pullSheaf_refine f (BaseMap.constant f P) hu hw r, BaseMap.cl_onC,
    cl_pull, ← kappa_refine s hv hw, cl_pull]
  apply transitionClass_eq_of_coboundary hw _ _ _ _ g hg
  intro i j y hi hj
  rw [transitionValue_pull r _ i j y hi hj,
    transitionValue_onC f z (r.index i) (r.index j) y (r.le i hi) (r.le j hj),
    transitionValue_pull s t i j y hi hj]
  exact h i j y hi hj

end ComplexGeometry
