module

public import ComplexGeometry.Sheaf.Comparison.Real.CechScalar
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass

/-!
# Changing a holomorphic cocycle by a real cocycle on the same cover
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {U : X → Opens X}

set_option backward.isDefEq.respectTransparency false in
theorem exists_imaginary_correction_of_real_cocycle (hu : iSup U = ⊤)
    {z : A (holomorphicAdditiveSheaf E X) U 1} (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0)
    {t : A (GX (TopCat.of X) ℝ) U 1} (ht : d (GX (TopCat.of X) ℝ) U 1 t = 0)
    (he : holomorphicCechClass hu hz = constantHolomorphicClass E X Complex.ofRealHom.toAddMonoidHom 1
      (kappa (GX (TopCat.of X) ℝ) 1 hu (cl t ht))) :
    ∃ g : ∀ i, HolomorphicFunction E (U i),
      ∀ (W : Opens X) (i j : X) (hi : W ≤ U i) (hj : W ≤ U j) (v : W),
      (holomorphicEdge z i j hi hj v).im =
        (g j ⟨v.val,hj v.property⟩ - g i ⟨v.val,hi v.property⟩).im := by
  let F := holomorphicAdditiveSheaf E X
  let φ := constantToHolomorphic E X Complex.ofRealHom.toAddMonoidHom
  let w := cm U φ 1 t
  have hw : d F U 1 w = 0 := by unfold w; rw [d_cm,ht,map_zero]
  have hh : cl z hz = cl w hw := by
    apply degree_one_inj F hu
    rw [← cl_cm φ t ht,kappa_natural]
    exact he
  have hd : d F U 1 (z - w) = 0 := by rw [map_sub,hz,hw,sub_self]
  have hc : cl (z - w) hd = 0 := (cl_sub z w hz hw).trans (sub_eq_zero.mpr hh)
  obtain ⟨u,hu'⟩ := (cl_zero_iff (z-w) hd).mp hc
  refine ⟨fun i ↦ point F.obj U u i le_rfl,?_⟩
  intro W i j hi hj v
  have h := delta_zero F.obj U u i j hi hj
  change edge F.obj U (d F U 0 u) i j hi hj = _ at h
  rw [hu'] at h
  have hv := congrArg (fun q : HolomorphicFunction E W ↦ q v) h
  change holomorphicEdge z i j hi hj v -
    (((edge (GX (TopCat.of X) ℝ).obj U t i j hi hj).val v : ℝ) : ℂ) = _ at hv
  have him := congrArg Complex.im hv
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at him
  exact him

end ComplexGeometry
