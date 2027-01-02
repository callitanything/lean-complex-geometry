module
public import ComplexGeometry.LineBundle.Section.Power.IntegralFlatNorm
public import ComplexGeometry.Sheaf.Period.Exponential.NormPullback
public import ComplexGeometry.LineBundle.Section.Power.IntegralFlatFrames
import ComplexGeometry.Sheaf.Period.Exponential.NormPrimitive
import ComplexGeometry.Sheaf.Period.Exponential.TransitionValue

/-! # Restricting a period using a locally constant flat coefficient -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology ANNS.ChapterII
namespace ComplexGeometry.LineCocycle.IntegralFlatFrames

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] {ι : Type*}
  {L : LineCocycle E X ι} {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames L U z m) (j : B → X) (hj : Continuous j)

/-- The centered pullback of the flat-frame cover. -/
def curveCover (b : B) : Opens B := Opens.comap ⟨j,hj⟩ (D.cover (j b))

/-- The pullback cover refines the pullback of the original integral cover. -/
def curveRefinement : Refinement (BaseMap.family (TopCat.ofHom ⟨j,hj⟩) U) (D.curveCover j hj) :=
  ⟨j,fun b _ h ↦ D.refines (j b) h⟩

/-- Coefficients on the pulled-back cover. -/
def curveCoefficient (s : L.sections) (b : B) (x : D.curveCover j hj b) : ℂ :=
  D.coefficient s (j b) ⟨j x.val,x.property⟩

/-- The pulled integral transition has the value of the original transition at the image point. -/
theorem pulledIntegralTransition_value (V : Opens B) (a b : B)
    (ha : V ≤ D.curveCover j hj a) (hb : V ≤ D.curveCover j hj b) (x : V) :
    (edge (GX (TopCat.of B) ℤ).obj (D.curveCover j hj)
      (pulledIntegralTransition (TopCat.ofHom ⟨j,hj⟩) (D.curveRefinement j hj) z) a b ha hb).val x =
      refinedIntegralTransition U D.cover D.refines z (j a) (j b)
        ⟨j x.val,ha x.property,hb x.property⟩ := by
  let p : TopCat.of B ⟶ TopCat.of X := TopCat.ofHom ⟨j,hj⟩
  let r := D.curveRefinement j hj
  rw [← Transition.value_edge]
  change Transition.value (pull (GX (TopCat.of B) ℤ).obj r 1
    (BaseMap.onC p (BaseMap.constant p ℤ) U 1 z)) a b x.val = _
  rw [transitionValue_pull r _ a b x.val (ha x.property) (hb x.property)]
  change Transition.value (BaseMap.onC p (BaseMap.constant p ℤ) U 1 z) (j a) (j b) x.val = _
  rw [transitionValue_onC p z (j a) (j b) x.val (D.refines _ (ha x.property)) (D.refines _ (hb x.property))]
  have hxmeet : j x.val ∈ meet (X := TopCat.of X) U ![j a,j b] := by
    intro k
    fin_cases k
    · exact D.refines _ (ha x.property)
    · exact D.refines _ (hb x.property)
  have he := Transition.value_eq z ![j a,j b] ⟨j x.val,hxmeet⟩
  change Transition.value z (j a) (j b) (j x.val) = (z ![j a,j b]).val ⟨j x.val,hxmeet⟩ at he
  change Transition.value z (j a) (j b) (j x.val) =
    integralCechTransition z (j a) (j b) ⟨j x.val,hxmeet⟩
  rw [integralCechTransition_apply]
  exact he

/-- A multiplier of modulus different from one and locally constant nonzero coefficients make the
real image of the pulled integral period vanish. -/
theorem pull_real_period_eq_zero (hm : 0 < m) (hu : iSup U = ⊤)
    (hz : d (GX (TopCat.of X) ℤ) U 1 z = 0) (s : L.sections)
    (hn : ‖D.multiplier‖ ≠ 1)
    (hs : ∀ b, s.val (j b) ≠ 0)
    (hloc : ∀ b, IsLocallyConstant (D.curveCoefficient j hj s b)) :
    Sheaf.H.map (ANNS.ChapterII.OrderedCech.TopologicalComparison.coefficient (TopCat.of B) (Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap) 1
      (BaseMap.pullConstant (TopCat.ofHom ⟨j,hj⟩) ℤ 1 (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz))) = 0 := by
  let p : TopCat.of B ⟶ TopCat.of X := TopCat.ofHom ⟨j,hj⟩
  let W := D.curveCover j hj
  let r := D.curveRefinement j hj
  have hw : iSup W = ⊤ := by
    apply top_unique
    intro b _
    exact Opens.mem_iSup.mpr ⟨b,D.mem (j b)⟩
  apply pullConstant_real_eq_zero_of_primitive p r hu hw z hz
  apply exists_real_primitive_of_integral_norm_transitions
    (pulledIntegralTransition p r z) ‖D.multiplier‖
    (norm_pos_iff.mpr D.multiplier_ne_zero) hn (D.curveCoefficient j hj s) hloc
  · intro b x
    exact (D.coefficient_eq_zero_iff s (j b) ⟨j x.val,x.property⟩).not.mpr (hs x.val)
  · intro V a b ha hb x
    let y : (D.cover (j a) ⊓ D.cover (j b) : Opens X) := ⟨j x.val,ha x.property,hb x.property⟩
    have hval := D.pulledIntegralTransition_value j hj V a b ha hb x
    change ‖D.coefficient s (j b) (Opens.inclusion inf_le_right y)‖ =
      ‖D.multiplier‖ ^ _ * ‖D.coefficient s (j a) (Opens.inclusion inf_le_left y)‖
    rw [hval,D.coefficient_change s (j a) (j b) y,norm_mul,D.norm_frameTransition hm]

end ComplexGeometry.LineCocycle.IntegralFlatFrames
