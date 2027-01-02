module
import ComplexGeometry.LineBundle.Section.Power.FlatCurve
import ComplexGeometry.LineBundle.Section.Power.FlatPeriod
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet
public import ComplexGeometry.LineBundle.Section.Power.FlatJacobian

/-! # Nonvanishing of the differential wedge from a restricted period -/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology ANNS.ChapterII
namespace ComplexGeometry.LineCocycle.IntegralFlatFrames

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] {ι κ : Type*}
  {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames L U z m) (Q : IntegralFlatFrames K U z m)
  (hcover : D.cover = Q.cover) (k : Basis (Fin 2) ℂ E)
  (s : L.sections) (t : K.sections) (j : B → X) (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j)

/-- A transverse zero curve carrying a nonzero restricted real period forces
the global differential wedge to be nonzero. -/
theorem globalWedge_ne_zero_of_restricted_period (hm : 0 < m) (hu : iSup U = ⊤)
    (hz : d (GX (TopCat.of X) ℤ) U 1 z = 0) (htrans : IsTransverseSection s)
    (hs : ∀ b, s.val (j b) = 0) (ht : ∀ b, t.val (j b) ≠ 0) (hn : ‖Q.multiplier‖ ≠ 1)
    (hperiod : Sheaf.H.map (ANNS.ChapterII.OrderedCech.TopologicalComparison.coefficient
        (TopCat.of B) (Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap) 1
      (BaseMap.pullConstant (TopCat.ofHom ⟨j,hj.continuous⟩) ℤ 1
        (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz))) ≠ 0) :
    D.globalWedge Q hcover k s t ≠ 0 := by
  intro hw
  let Q' := Q.refine D.cover (fun i ↦ le_of_eq (congrFun hcover i)) D.mem
  have hloc (b : B) : IsLocallyConstant (Q'.curveCoefficient j hj.continuous t b) := by
    let W := Q'.curveCover j hj.continuous b
    let jj : W → D.cover (j b) := fun x ↦ ⟨j x.val,x.property⟩
    have hjj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ jj := by
      apply (ContMDiff.subtypeVal_comp_iff (D.cover (j b)) jj).mp
      exact hj.comp contMDiff_subtypeVal
    have hwedge : ∀ x : W, (D.globalWedge Q hcover k s t).val (jj x).val = 0 := by
      intro x
      have h := congrFun (congrArg Subtype.val hw) (j x.val)
      exact h
    have hc := D.second_coefficient_locallyConstant_on_curve s Q hcover k t htrans (j b) jj hjj
      (fun x ↦ hs x.val) hwedge
    exact hc
  have hzero := Q'.pull_real_period_eq_zero j hj.continuous hm hu hz t hn ht hloc
  exact hperiod hzero

end ComplexGeometry.LineCocycle.IntegralFlatFrames
