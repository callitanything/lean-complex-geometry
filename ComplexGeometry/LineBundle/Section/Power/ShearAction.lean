module
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import ComplexGeometry.LineBundle.Section.Power.MultiplierDegree
public import ComplexGeometry.Topology.PuncturedSpace.WeightedHeight
import ComplexGeometry.Topology.GroupAction.Proper.FiniteDisplacement

/-! # Shear transformations of ℂ² minus the origin -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ComplexGeometry

/-- A scaled polynomial shear preserves the complement of the origin. -/
def shearComplexPair (a : ℂˣ) (k : ℤ) (n : ℕ) (hn : 0 < n) (v : PuncturedComplexPair) : PuncturedComplexPair :=
  ⟨((a : ℂ) * v.val.1, (a : ℂ) ^ n * (v.val.2 + (k : ℂ) * v.val.1 ^ n)), by
    intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only [Prod.fst_zero, Prod.snd_zero] at h₁ h₂
    have hv₁ : v.val.1 = 0 := (mul_eq_zero.mp h₁).resolve_left (Units.ne_zero a)
    have hv₂ : v.val.2 = 0 := by
      have h := (mul_eq_zero.mp h₂).resolve_left (pow_ne_zero n (Units.ne_zero a))
      simpa [hv₁, zero_pow (Nat.ne_of_gt hn)] using h
    exact v.property (Prod.ext hv₁ hv₂)⟩

/-- Polynomial shears compose by multiplying their scales and adding their exponents. -/
theorem shearComplexPair_comp (a b : ℂˣ) (k l : ℤ) (n : ℕ) (hn : 0 < n) (v : PuncturedComplexPair) :
    shearComplexPair a k n hn (shearComplexPair b l n hn v) = shearComplexPair (a * b) (k + l) n hn v := by
  apply Subtype.ext
  apply Prod.ext <;> simp only [shearComplexPair, Units.val_mul, mul_pow, Int.cast_add] <;> ring

/-- The shear with unit scale and zero exponent is the identity. -/
theorem shearComplexPair_one (n : ℕ) (hn : 0 < n) (v : PuncturedComplexPair) :
    shearComplexPair 1 0 n hn v = v := by
  apply Subtype.ext
  simp [shearComplexPair]
/-- The common-exponent multiplier group acts by polynomial shears. -/
@[instance_reducible] def commonMultiplierShearAction (a b : ℂˣ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (ha : ‖(a : ℂ)‖ ≠ 1) : MulAction (commonPowerMultipliers a b m) PuncturedComplexPair where
  smul g v := shearComplexPair g.val.1 (commonMultiplierDegree a b m g) n hn v
  one_smul v := by
    have hdeg := commonMultiplierDegree_mul a b hm ha 1 1
    simp only [one_mul] at hdeg
    have hzero : commonMultiplierDegree a b m 1 = 0 := by omega
    change shearComplexPair ((1 : commonPowerMultipliers a b m).val.1)
      (commonMultiplierDegree a b m 1) n hn v = v
    rw [hzero]
    exact shearComplexPair_one n hn v
  mul_smul g h v := by
    change shearComplexPair ((g * h).val.1) (commonMultiplierDegree a b m (g * h)) n hn v =
      shearComplexPair g.val.1 (commonMultiplierDegree a b m g) n hn
        (shearComplexPair h.val.1 (commonMultiplierDegree a b m h) n hn v)
    rw [commonMultiplierDegree_mul a b hm ha, shearComplexPair_comp]
    rfl

/-- A correction function intertwining the shear with diagonal multiplication. -/
def shearCorrection (r : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  z ^ n * ((Real.log ‖z‖ / Real.log r : ℝ) : ℂ)

/-- The correction tends continuously to zero at the origin for a positive power. -/
theorem shearCorrection_continuous (r : ℝ) (n : ℕ) (hn : 0 < n) :
    Continuous (shearCorrection r n) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have hbound : ∀ z : ℂ, ‖shearCorrection r (m + 1) z‖ =
        ‖z‖ ^ m * |‖z‖ * Real.log ‖z‖| / |Real.log r| := by
      intro z
      simp only [shearCorrection, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_mul, abs_of_nonneg (norm_nonneg z), pow_succ]
      ring
    have hcont : Continuous (fun z : ℂ ↦ ‖z‖ ^ m * |‖z‖ * Real.log ‖z‖| / |Real.log r|) :=
      ((continuous_norm.pow m).mul ((Real.continuous_mul_log.comp continuous_norm).abs)).div_const _
    have ht : Tendsto (fun z : ℂ ↦ ‖shearCorrection r (m + 1) z‖) (𝓝 0) (𝓝 0) := by
      have h := hcont.continuousAt.tendsto (x := (0 : ℂ))
      simp only [norm_zero, Real.log_zero, mul_zero, abs_zero, zero_div] at h
      exact h.congr' (Filter.Eventually.of_forall (fun z ↦ (hbound z).symm))
    change Tendsto (shearCorrection r (m + 1)) (𝓝 0) (𝓝 (shearCorrection r (m + 1) 0))
    have hzero : shearCorrection r (m + 1) 0 = 0 := by simp [shearCorrection]
    rw [hzero]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr ht
  · apply (continuousAt_id.pow n).mul
    apply Complex.continuous_ofReal.continuousAt.comp
    exact ((continuous_norm.continuousAt.log (norm_ne_zero_iff.mpr hz)).div_const _)

/-- The correction absorbs the integral shear when the scale has the prescribed norm. -/
theorem shearCorrection_scale (r : ℝ) (hr : 0 < r) (hr1 : r ≠ 1)
    (a : ℂˣ) (k : ℤ) (n : ℕ) (hn : 0 < n) (ha : ‖(a : ℂ)‖ = r ^ k) (z : ℂ) :
    shearCorrection r n ((a : ℂ) * z) =
      (a : ℂ) ^ n * (shearCorrection r n z + (k : ℂ) * z ^ n) := by
  by_cases hz : z = 0
  · subst z
    simp [shearCorrection, zero_pow (Nat.ne_of_gt hn)]
  · have hlog : Real.log ‖(a : ℂ) * z‖ / Real.log r =
        Real.log ‖z‖ / Real.log r + (k : ℝ) := by
      have hl : Real.log r ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hr hr1
      rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (Units.ne_zero a))
        (norm_ne_zero_iff.mpr hz), ha, Real.log_zpow]
      field_simp
      ring
    simp only [shearCorrection,mul_pow,hlog,Complex.ofReal_add,Complex.ofReal_intCast]
    ring

/-- The nonlinear change used to measure the displacement of a shear. -/
def shearStraighten (r : ℝ) (n : ℕ) (hn : 0 < n) (v : PuncturedComplexPair) : PuncturedComplexPair :=
  ⟨(v.val.1 ^ n, v.val.2 - shearCorrection r n v.val.1), by
    intro h
    have h₁ : v.val.1 ^ n = 0 := congrArg Prod.fst h
    have h₂ : v.val.2 - shearCorrection r n v.val.1 = 0 := congrArg Prod.snd h
    have hz : v.val.1 = 0 := by
      by_contra hz
      exact (pow_ne_zero n hz) h₁
    have hw : v.val.2 = 0 := by simpa [hz,shearCorrection,zero_pow (Nat.ne_of_gt hn)] using h₂
    exact v.property (Prod.ext hz hw)⟩

/-- The nonlinear change is continuous, including at z = 0. -/
theorem shearStraighten_continuous (r : ℝ) (n : ℕ) (hn : 0 < n) :
    Continuous (shearStraighten r n hn) := by
  apply Continuous.subtype_mk
  exact ((continuous_fst.comp continuous_subtypeVal).pow n).prodMk
    ((continuous_snd.comp continuous_subtypeVal).sub
      ((shearCorrection_continuous r n hn).comp (continuous_fst.comp continuous_subtypeVal)))

/-- The nonlinear change converts each shear to diagonal multiplication. -/
theorem shearStraighten_shear (r : ℝ) (hr : 0 < r) (hr1 : r ≠ 1)
    (a : ℂˣ) (k : ℤ) (n : ℕ) (hn : 0 < n) (ha : ‖(a : ℂ)‖ = r ^ k) (v : PuncturedComplexPair) :
    shearStraighten r n hn (shearComplexPair a k n hn v) =
      scaleComplexPair (a ^ n,a ^ n) (shearStraighten r n hn v) := by
  apply Subtype.ext
  apply Prod.ext
  · simp [shearStraighten,shearComplexPair,scaleComplexPair,mul_pow]
  · change (a : ℂ) ^ n * (v.val.2 + (k : ℂ) * v.val.1 ^ n) -
      shearCorrection r n ((a : ℂ) * v.val.1) =
      (a : ℂ) ^ n * (v.val.2 - shearCorrection r n v.val.1)
    rw [shearCorrection_scale r hr hr1 a k n hn ha]
    ring

/-- Each fixed polynomial shear is continuous. -/
theorem shearComplexPair_continuous (a : ℂˣ) (k : ℤ) (n : ℕ) (hn : 0 < n) :
    Continuous (shearComplexPair a k n hn) := by
  apply Continuous.subtype_mk
  exact ((continuous_const.mul (continuous_fst.comp continuous_subtypeVal)).prodMk
    (continuous_const.mul ((continuous_snd.comp continuous_subtypeVal).add
      (continuous_const.mul ((continuous_fst.comp continuous_subtypeVal).pow n)))))

/-- A fixed shear is a self-homeomorphism of ℂ² minus the origin. -/
def shearComplexPairHomeomorph (a : ℂˣ) (k : ℤ) (n : ℕ) (hn : 0 < n) :
    PuncturedComplexPair ≃ₜ PuncturedComplexPair where
  toFun := shearComplexPair a k n hn
  invFun := shearComplexPair a⁻¹ (-k) n hn
  left_inv v := by
    rw [shearComplexPair_comp]
    simpa using shearComplexPair_one n hn v
  right_inv v := by
    rw [shearComplexPair_comp]
    simpa using shearComplexPair_one n hn v
  continuous_toFun := shearComplexPair_continuous a k n hn
  continuous_invFun := shearComplexPair_continuous a⁻¹ (-k) n hn

/-- The common-exponent shear action is properly discontinuous. -/
theorem commonMultiplierShear_proper (a b : ℂˣ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (ha : ‖(a : ℂ)‖ ≠ 1) :
    let _ := commonMultiplierShearAction a b m n hm hn ha
    ProperlyDiscontinuousSMul (commonPowerMultipliers a b m) PuncturedComplexPair := by
  let _ := commonMultiplierShearAction a b m n hm hn ha
  let r : ℝ := ‖(a : ℂ)‖
  have hr : 0 < r := norm_pos_iff.mpr (Units.ne_zero a)
  have hr1 : r ≠ 1 := ha
  have hrn : 0 < r ^ n := pow_pos hr _
  have hrn1 : r ^ n ≠ 1 := by
    intro h
    exact hr1 ((pow_eq_one_iff_of_nonneg hr.le (Nat.ne_of_gt hn)).mp h)
  apply properlyDiscontinuousSMul_of_finite_integer_displacement
    (commonMultiplierDegree a b m) (finite_commonMultiplierDegree_fiber a b hm)
    (fun p ↦ weightedPairHeight 1 (r ^ n) (shearStraighten r n hn p.2) -
      weightedPairHeight 1 (r ^ n) (shearStraighten r n hn p.1))
  · exact (((weightedPairHeight_continuous (by norm_num) _).comp
        (shearStraighten_continuous r n hn)).comp continuous_snd).sub
      (((weightedPairHeight_continuous (by norm_num) _).comp
        (shearStraighten_continuous r n hn)).comp continuous_fst)
  · intro g v
    have hnorm : ‖((g.val.1 ^ n : ℂˣ) : ℂ)‖ = (r ^ n) ^ commonMultiplierDegree a b m g := by
      rw [Units.val_pow_eq_pow_val,norm_pow,commonMultiplierDegree_norm a b hm]
      calc
        (r ^ commonMultiplierDegree a b m g) ^ n =
            r ^ (commonMultiplierDegree a b m g * (n : ℤ)) := by rw [zpow_mul,zpow_natCast]
        _ = r ^ ((n : ℤ) * commonMultiplierDegree a b m g) := by rw [mul_comm]
        _ = (r ^ n) ^ commonMultiplierDegree a b m g := by rw [zpow_mul,zpow_natCast]
    have he := weightedPairHeight_scale (g.val.1 ^ n,g.val.1 ^ n)
      (shearStraighten r n hn v) (a := r ^ n) (b := r ^ n) (r := (1 : ℝ)) hrn hrn hrn1 (Real.rpow_one _) (commonMultiplierDegree a b m g) hnorm hnorm
    change weightedPairHeight 1 (r ^ n) (shearStraighten r n hn
      (shearComplexPair g.val.1 (commonMultiplierDegree a b m g) n hn v)) - _ = _
    rw [shearStraighten_shear r hr hr1 g.val.1 (commonMultiplierDegree a b m g) n hn
      (commonMultiplierDegree_norm a b hm g),he]
    ring

/-- The discrete copy acts by the underlying shear action. -/
@[instance_reducible] def discreteMultiplierShearAction (a b : ℂˣ) (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) (ha : ‖(a : ℂ)‖ ≠ 1) :
    MulAction (ANNS.CousinData.DiscreteCopy (commonPowerMultipliers a b m)) PuncturedComplexPair := by
  let _ := commonMultiplierShearAction a b m n hm hn ha
  exact MulAction.compHom PuncturedComplexPair (ANNS.CousinData.discreteGroupEquiv _).toMonoidHom

/-- Proper discontinuity passes to the discrete copy of the multiplier group. -/
theorem discreteMultiplierShear_proper (a b : ℂˣ) (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) (ha : ‖(a : ℂ)‖ ≠ 1) :
    let _ := discreteMultiplierShearAction a b m n hm hn ha
    ProperlyDiscontinuousSMul (ANNS.CousinData.DiscreteCopy (commonPowerMultipliers a b m)) PuncturedComplexPair := by
  let _ := discreteMultiplierShearAction a b m n hm hn ha
  let _ := commonMultiplierShearAction a b m n hm hn ha
  let H := commonPowerMultipliers a b m
  let _ : ProperlyDiscontinuousSMul H PuncturedComplexPair := commonMultiplierShear_proper a b m n hm hn ha
  refine ⟨?_⟩
  intro A B hA hB
  have hf : {g : H | ((g • ·) '' A ∩ B).Nonempty}.Finite := finite_disjoint_inter_image hA hB
  have hi : Function.Injective (fun g : ANNS.CousinData.DiscreteCopy H ↦ g.ofTopology) :=
    (ANNS.CousinData.discreteGroupEquiv H).injective
  exact hf.preimage hi.injOn

end ComplexGeometry
