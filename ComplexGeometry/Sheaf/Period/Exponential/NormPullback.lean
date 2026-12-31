module
public import ComplexGeometry.Sheaf.Period.Exponential.NormPrimitive
public import ComplexGeometry.Sheaf.Period.Exponential.TransitionValue

/-! # Vanishing of a real period by locally constant norm transitions -/

public section
open Function Filter Set TopologicalSpace CategoryTheory Opposite
open scoped Topology
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology ANNS.ChapterII
namespace ComplexGeometry

variable {X Y : TopCat.{0}} {ι κ : Type} {U : ι → Opens X} {W : κ → Opens Y}
  (p : Y ⟶ X) (r : Refinement (BaseMap.family p U) W)
  (hu : iSup U = ⊤) (hw : iSup W = ⊤)
  (z : A (GX X ℤ) U 1) (hz : d (GX X ℤ) U 1 z = 0)

/-- The integral cocycle pulled to a specified refinement of the target cover. -/
@[expose] def pulledIntegralTransition : A (GX Y ℤ) W 1 :=
  pull (GX Y ℤ).obj r 1 (BaseMap.onC p (BaseMap.constant p ℤ) U 1 z)

include hz in
theorem pulledIntegralTransition_closed : d (GX Y ℤ) W 1 (pulledIntegralTransition p r z) = 0 := by
  rw [pulledIntegralTransition,d_pull,BaseMap.d_onC,hz,map_zero,map_zero]

include hw in
/-- If the pulled cocycle has a primitive after passing to real coefficients,
then the real image of the pulled cohomology class vanishes. -/
theorem pullConstant_real_eq_zero_of_primitive
    (h : ∃ v : A (GX Y ℝ) W 0,
      d (GX Y ℝ) W 0 v = cm W (coefficient Y (Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap) 1
        (pulledIntegralTransition p r z)) :
    Sheaf.H.map (coefficient Y (Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap) 1
      (BaseMap.pullConstant p ℤ 1 (kappa (GX X ℤ) 1 hu (cl z hz))) = 0 := by
  let zB := pulledIntegralTransition p r z
  have hzB : d (GX Y ℤ) W 1 zB = 0 := pulledIntegralTransition_closed p r z hz
  have hzR : d (GX Y ℝ) W 1
      (cm W (coefficient Y (Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap) 1 zB) = 0 := by
    rw [d_cm,hzB,map_zero]
  have hc : cl (cm W (coefficient Y (Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap) 1 zB) hzR = 0 :=
    (cl_zero_iff _ _).mpr h
  rw [BaseMap.pullConstant, BaseMap.pullSheaf_refine p (BaseMap.constant p ℤ) hu hw r,
    BaseMap.cl_onC, cl_pull, ← kappa_natural, cl_cm]
  change kappa (GX Y ℝ) 1 hw (cl _ hzR) = 0
  rw [hc,map_zero]

end ComplexGeometry
