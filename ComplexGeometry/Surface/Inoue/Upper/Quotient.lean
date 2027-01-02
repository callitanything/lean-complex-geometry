module

public import ComplexGeometry.Surface.Inoue.Upper.Family.Extension
public import ComplexGeometry.Surface.Inoue.ExpandingCover
import ComplexGeometry.Topology.GroupAction.Proper.CyclicDisplacement
public import ComplexGeometry.Manifold.Quotient.FreeQuotient
public import ComplexGeometry.Surface.Classification.Basic

/-!
# From the group of a height level to the compact surface
-/

@[expose] public noncomputable section

open Function Set Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.UpperExtension

open InouePlane

variable (d : UpperExtension)

/-- Logarithmic height changes by one at each step. -/
def time (x : InouePlane) := Real.log (height x) / Real.log d.step.a

theorem continuous_time : Continuous d.time :=
  (continuous_height.log (fun x ↦ (height_pos x).ne')).div_const _

theorem time_zpow (n : ℤ) (x : InouePlane) :
    d.time (d.step ^ n • x) = d.time x + n := by
  unfold time
  rw [height_smul, zpow_a, Real.log_mul (zpow_pos d.step.pos _).ne' (height_pos x).ne',
    Real.log_zpow, add_div, mul_div_cancel_right₀ _ (Real.log_pos d.expands).ne', add_comm]

private theorem exists_height (x : InouePlane) :
    ∃ n : ℤ, height (d.step ^ n • x) ∈ Icc 1 d.step.a := by
  let n : ℤ := -⌊d.time x⌋
  have he : d.time (d.step ^ n • x) = Int.fract (d.time x) := by
    rw [d.time_zpow, Int.fract]
    simp [n, sub_eq_add_neg]
  have h₀ : 0 ≤ d.time (d.step ^ n • x) := he.symm ▸ Int.fract_nonneg _
  have h₁ : d.time (d.step ^ n • x) ≤ 1 := he.symm ▸ (Int.fract_lt_one _).le
  unfold time at h₀ h₁
  have hd := Real.log_pos d.expands
  refine ⟨n, (Real.log_le_log_iff one_pos (height_pos _)).mp ?_,
    (Real.log_le_log_iff (height_pos _) d.step.pos).mp ?_⟩
  · rw [Real.log_one]
    exact (le_div_iff₀ hd).mp h₀ |>.trans' (zero_mul _).ge
  simpa using (div_le_iff₀ hd).mp h₁

instance proper [ProperlyDiscontinuousSMul d.level InouePlane] :
    ProperlyDiscontinuousSMul d.group InouePlane := by
  apply properlyDiscontinuousSMul_of_cyclic_displacement d.group d.level d.step
    d.normal_form d.time d.continuous_time
  · intro l hl x
    simp [time, height_smul, (d.diagonal_eq hl).1]
  intro x
  simpa using d.time_zpow 1 x

instance free [IsCancelSMul d.level InouePlane] : IsCancelSMul d.group InouePlane := by
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro g x hg
  have he : g.val.a * height x = 1 * height x := by
    rw [← height_smul, show g.val • x = x from hg, one_mul]
  have hl := (d.mem_level_iff g).mpr (mul_right_cancel₀ (height_pos x).ne' he)
  have ht := isCancelSMul_iff_eq_one_of_smul_eq.mp (inferInstance : IsCancelSMul d.level InouePlane)
    ⟨g.val, hl⟩ x hg
  exact Subtype.ext (congrArg (fun l : d.level ↦ l.val) ht)

abbrev Surface := MulAction.orbitRel.Quotient d.group InouePlane

abbrev proj : InouePlane → d.Surface := orbitProjection d.group

theorem compact_of_level
    (h : ∃ K : Set InouePlane, IsCompact K ∧ ∀ x : InouePlane, height x ∈ Icc 1 d.step.a →
      ∃ l ∈ d.level, l • x ∈ K) : CompactSpace d.Surface := by
  obtain ⟨K, hK, he⟩ := h
  suffices d.proj '' K = univ by
    apply isCompact_univ_iff.mp
    rw [← this]
    exact hK.image continuous_quot_mk
  apply eq_univ_of_forall
  intro y
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
  obtain ⟨n, hn⟩ := d.exists_height x
  obtain ⟨l, hl, hk⟩ := he _ hn
  let g : d.group := ⟨l * d.step ^ n, d.group.mul_mem (d.le_group hl)
    (d.group.zpow_mem d.step_mem n)⟩
  refine ⟨g • x, ?_, orbitProjection_smul d.group g x⟩
  change (l * d.step ^ n) • x ∈ K
  rwa [mul_smul]

variable [ProperlyDiscontinuousSMul d.level InouePlane] [IsCancelSMul d.level InouePlane]

theorem quotient : IsQuotientCoveringMap d.proj d.group :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

theorem hasExpandingCover : HasExpandingCover (ℂ × ℂ) d.Surface :=
  ⟨_, d.proj, d.expanding, d.quotient, isLocalDiffeomorph_orbitProjection d.group⟩

theorem surface [CompactSpace d.Surface] : IsCompactComplexSurface (ℂ × ℂ) d.Surface :=
  ⟨inferInstance, inferInstance, inferInstance, d.hasExpandingCover.connectedSpace,
    by simp [finrank_prod]⟩

end ComplexGeometry.UpperExtension
