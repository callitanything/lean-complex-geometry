module

import ComplexGeometry.Curve.Period.AreaCorrection
import ComplexGeometry.Sheaf.Period.Primitive.FixedCocycle
import ComplexGeometry.Sheaf.Comparison.Real.RefinedPeriod
import ComplexGeometry.Sheaf.Period.Exponential.LocallyConstantPrimitive
public import ANNS.ChapterII.TransitionEdges
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass
import ComplexGeometry.Curve.Period.CorrectedSquare
import ComplexGeometry.Sheaf.Comparison.Real.PeriodDifference

/-!
# A holomorphic period with exact area vanishes on a compact curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module
open ANNS.ChapterII

open scoped ComplexConjugate

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] {U : B → Opens B}

set_option backward.isDefEq.respectTransparency false in
theorem period_eq_zero_of_area (hu : iSup U = ⊤) (z : A (GX (TopCat.of B) ℂ) U 1)
    (hz : d (GX (TopCat.of B) ℂ) U 1 z = 0)
    (hh : constantHolomorphicClass ℂ B (AddMonoidHom.id ℂ) 1 (kappa (GX (TopCat.of B) ℂ) 1 hu (cl z hz)) = 0)
    (c : B → B → B → ℝ)
    (hc : ∀ (W : Opens B) (i j : B) (_ : W ≤ U i) (_ : W ≤ U j),
      IsLocallyConstant (fun v : W ↦ c i j v))
    (ha : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      c i j x + c j k x - c i k x =
        ((Transition.value (X := TopCat.of B) (G := ℂ) z j k x) * conj (Transition.value (X := TopCat.of B) (G := ℂ) z i j x)).im) :
    kappa (GX (TopCat.of B) ℂ) 1 hu (cl z hz) = 0 := by
  obtain ⟨g,hg,hd⟩ :=
    (constantHolomorphicClass_eq_zero_iff_primitive (AddMonoidHom.id ℂ) hu z hz).mp hh
  have hl := isLocallyConstant_period_difference z (AddMonoidHom.id ℂ) g hd
  have hv (i j x) (hi : x ∈ U i) (hj : x ∈ U j) :
      Transition.value (X := TopCat.of B) (G := ℂ) z i j x = g j x - g i x := hd i j x hi hj
  obtain ⟨t,ht,he⟩ := exists_corrected_square_cocycle g hg hl c hc (by
    intro i j k x hi hj hk
    rw [ha i j k x hi hj hk,hv j k x hj hk,hv i j x hi hj])
  obtain ⟨V,hV,r,hr⟩ := locallyConstant_of_square_cocycle hu g hg ht he
  let F := GX (TopCat.of B) ℂ
  let v := pull F.obj r 1 z
  have hv' : d F V 1 v = 0 := by unfold v; rw [d_pull r z,hz,map_zero]
  have hcl : kappa F 1 hV (cl v hv') = kappa (GX (TopCat.of B) ℂ) 1 hu (cl z hz) := by
    unfold v
    rw [← cl_pull r z hz,kappa_refine]
  rw [← hcl]
  suffices hx : cl v hv' = 0 by rw [hx,map_zero]
  apply (cl_zero_iff _ _).mpr
  refine exists_primitive_of_locallyConstant _ hr ?_
  intro W i j hi hj x
  rw [← Transition.value_edge v i j hi hj x,transition_value_pull r z i j x
    (hi x.property) (hj x.property)]
  exact (hv _ _ _ (r.le i (hi x.property)) (r.le j (hj x.property))).symm

end ComplexGeometry
