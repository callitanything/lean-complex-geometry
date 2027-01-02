module
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveWedge
public import ComplexGeometry.LineBundle.Section.Power.FlatCurve
public import ComplexGeometry.LineBundle.Section.Power.FlatPeriod
import ComplexGeometry.LineBundle.Section.Power.IntegralFlatNorm
import ComplexGeometry.Manifold.OneForm.Holomorphic.WedgeCurve
import ComplexGeometry.Sheaf.Period.Exponential.NormPrimitive
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-! # The Čech differential wedge on a transverse curve -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module CategoryTheory Opposite
open scoped ContDiff Manifold Topology
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology ANNS.ChapterII
open ANNS.ChapterII.OrderedCech.Comparison.Along
namespace ComplexGeometry.LineCocycle.IntegralFlatFrames
variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] {ι : Type*}
  {F : LineCocycle E X ι} {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames F U z m) (k : Basis (Fin 2) ℂ E) (s : F.sections)
  (n : ℕ) (c : A (additiveSheaf ((F.power n).moduleSheaf)) U 0)

/-- A vanishing wedge makes the second Čech coordinate locally constant on a transverse zero curve. -/
theorem primitiveCoefficient_locallyConstant_on_curve
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z)
    (htrans : IsTransverseSection s) (i : X) (j : B → D.cover i)
    (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hzero : ∀ b, s.val (j b).val = 0)
    (hwedge : ∀ b, (D.primitiveGlobalWedge k s n c hc).val (j b).val = 0) :
    IsLocallyConstant (fun b ↦ D.primitiveCoefficient n c i (j b)) := by
  apply locallyConstant_restriction_of_wedge k hj (D.coefficient_contMDiff s i)
    (D.primitiveCoefficient_contMDiff n c i)
  · intro b
    exact (D.coefficient_eq_zero_iff s i (j b)).mpr (hzero b)
  · intro b
    exact D.coefficient_differential_ne_zero s htrans i (j b) (hzero b)
  · intro b
    have hw := hwedge b
    rw [D.primitiveGlobalWedge_apply k s n c hc i (j b),D.primitiveLocalWedge_apply k s n c i (j b)] at hw
    exact (mul_eq_zero.mp hw).resolve_right (pow_ne_zero _ (D.frame_ne_zero i (j b)))
/-- The Čech coefficient pulled back to a curve. -/
def primitiveCurveCoefficient (j : B → X) (hj : Continuous j) (b : B)
    (x : D.curveCover j hj b) : ℂ :=
  D.primitiveCoefficient n c (j b) ⟨j x.val,x.property⟩

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] in
/-- Nonzero locally constant Čech coefficients force the restricted period to vanish. -/
theorem primitive_pull_real_period_eq_zero (j : B → X) (hj : Continuous j)
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z)
    (hm : 0 < m) (hu : iSup U = ⊤) (hz : d (GX (TopCat.of X) ℤ) U 1 z = 0)
    (hnpos : 0 < n) (hn : ‖D.multiplier‖ ^ n ≠ 1)
    (hs : ∀ b, s.val (j b) = 0)
    (hne : ∀ b x, D.primitiveCurveCoefficient n c j hj b x ≠ 0)
    (hloc : ∀ b, IsLocallyConstant (D.primitiveCurveCoefficient n c j hj b)) :
    Sheaf.H.map (ANNS.ChapterII.OrderedCech.TopologicalComparison.coefficient (TopCat.of B)
      (Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap) 1
      (BaseMap.pullConstant (TopCat.ofHom ⟨j,hj⟩) ℤ 1
        (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz))) = 0 := by
  let p : TopCat.of B ⟶ TopCat.of X := TopCat.ofHom ⟨j,hj⟩
  let W := D.curveCover j hj
  let r := D.curveRefinement j hj
  have hw : iSup W = ⊤ := by
    apply top_unique
    intro b _
    exact Opens.mem_iSup.mpr ⟨b,D.mem (j b)⟩
  apply pullConstant_real_eq_zero_of_primitive p r hu hw z hz
  apply exists_real_primitive_of_integral_norm_transitions
    (pulledIntegralTransition p r z) (‖D.multiplier‖ ^ n)
    (pow_pos (norm_pos_iff.mpr D.multiplier_ne_zero) _) hn
    (D.primitiveCurveCoefficient n c j hj) hloc hne
  intro V a b ha hb x
  let y : (D.cover (j a) ⊓ D.cover (j b) : Opens X) := ⟨j x.val,ha x.property,hb x.property⟩
  have hval := D.pulledIntegralTransition_value j hj V a b ha hb x
  change ‖D.primitiveCoefficient n c (j b) (Opens.inclusion inf_le_right y)‖ = _
  have hs' : D.coefficient s (j a) (Opens.inclusion inf_le_left y) = 0 :=
    (D.coefficient_eq_zero_iff s (j a) _).mpr (hs x.val)
  rw [hval,D.primitiveCoefficient_change s n c hc (j a) (j b) y,hs']
  simp only [zero_pow (Nat.ne_of_gt hnpos), mul_zero, add_zero, norm_mul, norm_pow]
  rw [D.norm_frameTransition hm]
  let t : ℤ := refinedIntegralTransition U D.cover D.refines z (j a) (j b) y
  have hpow : (‖D.multiplier‖ ^ t) ^ n = (‖D.multiplier‖ ^ n) ^ t := by
    calc
      (‖D.multiplier‖ ^ t) ^ n = ‖D.multiplier‖ ^ (t * (n : ℤ)) := by rw [zpow_mul,zpow_natCast]
      _ = ‖D.multiplier‖ ^ ((n : ℤ) * t) := by rw [mul_comm]
      _ = (‖D.multiplier‖ ^ n) ^ t := by rw [zpow_mul,zpow_natCast]
  change (‖D.multiplier‖ ^ t) ^ n *
    ‖D.primitiveCoefficient n c (j a) (Opens.inclusion inf_le_left y)‖ =
    (‖D.multiplier‖ ^ n) ^ t *
    ‖D.primitiveCoefficient n c (j a) (Opens.inclusion inf_le_left y)‖
  rw [hpow]

/-- A nonzero restricted period forces the Čech differential wedge to be nonzero. -/
theorem primitiveGlobalWedge_ne_zero_on_curve_of_restricted_period
    (j : B → X) (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j)
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z)
    (hm : 0 < m) (hu : iSup U = ⊤) (hz : d (GX (TopCat.of X) ℤ) U 1 z = 0)
    (hnpos : 0 < n) (hn : ‖D.multiplier‖ ≠ 1) (htrans : IsTransverseSection s)
    (hs : ∀ b, s.val (j b) = 0)
    (hne : ∀ b x, D.primitiveCurveCoefficient n c j hj.continuous b x ≠ 0)
    (hperiod : Sheaf.H.map (ANNS.ChapterII.OrderedCech.TopologicalComparison.coefficient
        (TopCat.of B) (Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap) 1
      (BaseMap.pullConstant (TopCat.ofHom ⟨j,hj.continuous⟩) ℤ 1
        (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz))) ≠ 0) :
    ∃ b, (D.primitiveGlobalWedge k s n c hc).val (j b) ≠ 0 := by
  by_contra! hw
  have hloc (b : B) : IsLocallyConstant (D.primitiveCurveCoefficient n c j hj.continuous b) := by
    let W := D.curveCover j hj.continuous b
    let jj : W → D.cover (j b) := fun x ↦ ⟨j x.val,x.property⟩
    have hjj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ jj := by
      apply (ContMDiff.subtypeVal_comp_iff (D.cover (j b)) jj).mp
      exact hj.comp contMDiff_subtypeVal
    have hwedge : ∀ x : W, (D.primitiveGlobalWedge k s n c hc).val (jj x).val = 0 := by
      intro x
      exact hw x.val
    exact D.primitiveCoefficient_locallyConstant_on_curve k s n c hc htrans (j b) jj hjj
      (fun x ↦ hs x.val) hwedge
  have hn' : ‖D.multiplier‖ ^ n ≠ 1 := by
    intro h
    exact hn ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.ne_of_gt hnpos)).mp h)
  exact hperiod (D.primitive_pull_real_period_eq_zero s n c j hj.continuous hc hm hu hz hnpos hn' hs hne hloc)

end ComplexGeometry.LineCocycle.IntegralFlatFrames
