module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Collapse of a coordinate ball to a sphere

On a manifold with a chart to a Euclidean space `F` there is a smooth map to the unit sphere of
`F × ℝ` which is a stereographic coordinate near a given point and is constant outside a coordinate
ball.

The stereographic projection of Mathlib is not used. Its inverse is not defined at infinity, and
the homogeneous formula in `s` and `z` shows that the map stays smooth where the cutoff `s`
vanishes.
-/

@[expose] public section
noncomputable section
namespace ComplexGeometry.SphereCollapse
open Set Filter Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

local notation "V" => WithLp 2 (F × ℝ)

/-- The inverse stereographic coordinate in homogeneous form, for `s ^ 2 + ‖z‖ ^ 2 ≠ 0`. -/
def homogeneous (s : ℝ) (z : F) : V :=
  (s ^ 2 + ‖z‖ ^ 2)⁻¹ • WithLp.toLp 2 ((2 * s) • z, ‖z‖ ^ 2 - s ^ 2)

theorem norm_homogeneous {s : ℝ} {z : F} (h : s ^ 2 + ‖z‖ ^ 2 ≠ 0) : ‖homogeneous s z‖ = 1 := by
  have hp : 0 < s ^ 2 + ‖z‖ ^ 2 := lt_of_le_of_ne (by positivity) h.symm
  have hn : ‖(WithLp.toLp 2 ((2 * s) • z, ‖z‖ ^ 2 - s ^ 2) : V)‖ = s ^ 2 + ‖z‖ ^ 2 := by
    rw [WithLp.prod_norm_eq_of_L2]
    refine (Real.sqrt_eq_iff_mul_self_eq (by positivity) hp.le).mpr ?_
    change ‖(2 * s) • z‖ ^ 2 + ‖‖z‖ ^ 2 - s ^ 2‖ ^ 2 =
      (s ^ 2 + ‖z‖ ^ 2) * (s ^ 2 + ‖z‖ ^ 2)
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]
    ring
  rw [homogeneous, norm_smul, hn, norm_inv, Real.norm_eq_abs, abs_of_pos hp, inv_mul_cancel₀ h]

/-- For `s = 0` and `z ≠ 0` the value is the point `(0, 1)`. -/
private theorem homogeneous_zero {z : F} (h : z ≠ 0) :
    homogeneous 0 z = (WithLp.toLp 2 ((0 : F), (1 : ℝ)) : V) := by
  have hz : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h)
  rw [homogeneous]
  refine (WithLp.toLp_smul 2 _ _).symm.trans (congrArg _ (Prod.ext ?_ ?_))
  · simp
  · simp [hz]

private theorem contDiffAt_homogeneous {s : ℝ} {z : F} (h : s ^ 2 + ‖z‖ ^ 2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × F ↦ homogeneous p.1 p.2) (s, z) := by
  have hn : ContDiff ℝ ∞ (fun p : ℝ × F ↦ ‖p.2‖ ^ 2) := contDiff_snd.norm_sq ℝ
  have hs : ContDiff ℝ ∞ (fun p : ℝ × F ↦ p.1 ^ 2) := contDiff_fst.pow 2
  have hv : ContDiff ℝ ∞ (fun p : ℝ × F ↦
      (WithLp.toLp 2 ((2 * p.1) • p.2, ‖p.2‖ ^ 2 - p.1 ^ 2) : V)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ F ℝ).symm.contDiff.comp
      (((contDiff_const.mul contDiff_fst).smul contDiff_snd).prodMk (hn.sub hs))
  exact ((hs.add hn).contDiffAt.inv h).smul hv.contDiffAt

/-- The unit sphere of `F × ℝ`. -/
abbrev Sphere (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : Type :=
  sphere (0 : WithLp 2 (F × ℝ)) 1

/-- The point at infinity. -/
def pole (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : Sphere F :=
  ⟨WithLp.toLp 2 (0, 1), by simp⟩

omit [InnerProductSpace ℝ F] in
theorem one_add_ne (z : F) : (1 : ℝ) ^ 2 + ‖z‖ ^ 2 ≠ 0 := by positivity

/-- The inverse stereographic coordinate. -/
def inverse (z : F) : Sphere F :=
  ⟨homogeneous 1 z, mem_sphere_zero_iff_norm.mpr (norm_homogeneous (one_add_ne z))⟩

private theorem homogeneous_snd (s : ℝ) (z : F) :
    (homogeneous s z).snd = (s ^ 2 + ‖z‖ ^ 2)⁻¹ * (‖z‖ ^ 2 - s ^ 2) := rfl

private theorem homogeneous_fst (s : ℝ) (z : F) :
    (homogeneous s z).fst = (s ^ 2 + ‖z‖ ^ 2)⁻¹ • (2 * s) • z := rfl

/-- The height detects the unit ball when the cutoff is at most one. -/
private theorem norm_lt_one_of_snd_neg {s : ℝ} {z : F} (h₀ : 0 ≤ s) (h₁ : s ≤ 1)
    (h : (homogeneous s z).snd < 0) : ‖z‖ < 1 := by
  rw [homogeneous_snd] at h
  have hp : 0 ≤ (s ^ 2 + ‖z‖ ^ 2)⁻¹ := by positivity
  have hn : ‖z‖ ^ 2 - s ^ 2 < 0 := by
    by_contra! hc
    exact absurd h (not_lt.mpr (mul_nonneg hp hc))
  nlinarith [norm_nonneg z]

theorem inverse_snd_neg {z : F} (h : ‖z‖ < 1) : (inverse z).val.snd < 0 := by
  change (homogeneous 1 z).snd < 0
  rw [homogeneous_snd]
  have hp : 0 < ((1 : ℝ) ^ 2 + ‖z‖ ^ 2)⁻¹ := by positivity
  exact mul_neg_of_pos_of_neg hp (by nlinarith [norm_nonneg z])

private theorem inverse_snd_ne (z : F) : 1 - (inverse z).val.snd ≠ 0 := by
  change 1 - (homogeneous 1 z).snd ≠ 0
  rw [homogeneous_snd]
  have := one_add_ne z
  have h : 1 - ((1 : ℝ) ^ 2 + ‖z‖ ^ 2)⁻¹ * (‖z‖ ^ 2 - 1 ^ 2) = 2 * ((1 : ℝ) ^ 2 + ‖z‖ ^ 2)⁻¹ := by
    field_simp
    ring
  rw [h]
  exact mul_ne_zero two_ne_zero (inv_ne_zero this)

/-- The stereographic coordinate from the pole. -/
def coordinate (y : Sphere F) : F := (1 - y.val.snd)⁻¹ • y.val.fst

theorem coordinate_inverse (z : F) : coordinate (inverse z) = z := by
  have h := inverse_snd_ne z
  change (1 - (homogeneous 1 z).snd)⁻¹ • (homogeneous 1 z).fst = z
  change 1 - (homogeneous 1 z).snd ≠ 0 at h
  rw [homogeneous_snd] at h ⊢
  rw [homogeneous_fst, smul_smul, smul_smul]
  have := one_add_ne z
  convert one_smul ℝ z using 2
  field_simp at h ⊢
  ring_nf

theorem inverse_coordinate {y : Sphere F} (h : y ≠ pole F) : inverse (coordinate y) = y := by
  obtain ⟨⟨a, b⟩, hy⟩ := y
  have hn : ‖a‖ ^ 2 + b ^ 2 = 1 := by
    have h₁ := mem_sphere_zero_iff_norm.mp hy
    rw [WithLp.prod_norm_eq_of_L2, Real.sqrt_eq_one] at h₁
    simpa [Real.norm_eq_abs, sq_abs] using h₁
  have hb : b ≠ 1 := by
    rintro rfl
    have ha : a = 0 := by
      have : ‖a‖ ^ 2 = 0 := by linarith
      simpa using this
    subst ha
    exact h rfl
  have hb' : 1 - b ≠ 0 := sub_ne_zero.mpr hb.symm
  have hz : ‖(1 - b)⁻¹ • a‖ ^ 2 = (1 + b) * (1 - b)⁻¹ := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    linear_combination hn
  apply Subtype.ext
  change homogeneous 1 ((1 - b)⁻¹ • a) = WithLp.toLp 2 (a, b)
  rw [homogeneous, hz]
  refine (WithLp.toLp_smul 2 _ _).symm.trans (congrArg _ (Prod.ext ?_ ?_))
  · change ((1 : ℝ) ^ 2 + (1 + b) * (1 - b)⁻¹)⁻¹ • (2 * (1 : ℝ)) • (1 - b)⁻¹ • a = a
    rw [smul_smul, smul_smul]
    convert one_smul ℝ a using 2
    have h2 : (1 : ℝ) ^ 2 + (1 + b) * (1 - b)⁻¹ = 2 * (1 - b)⁻¹ := by field_simp; ring
    rw [h2]
    field_simp
  · change ((1 : ℝ) ^ 2 + (1 + b) * (1 - b)⁻¹)⁻¹ * ((1 + b) * (1 - b)⁻¹ - 1 ^ 2) = b
    have h2 : (1 : ℝ) ^ 2 + (1 + b) * (1 - b)⁻¹ = 2 * (1 - b)⁻¹ := by field_simp; ring
    rw [h2]
    field_simp
    ring

theorem inverse_ne_pole (z : F) : inverse z ≠ pole F := fun h ↦
  inverse_snd_ne z (by rw [h]; exact sub_self 1)

section Smooth

variable {n : ℕ} [Fact (Module.finrank ℝ (WithLp 2 (F × ℝ)) = n + 1)]

theorem contMDiff_inverse : ContMDiff 𝓘(ℝ, F) (𝓡 n) ∞ (inverse (F := F)) := by
  refine ContMDiff.codRestrict_sphere (f := fun z : F ↦ homogeneous 1 z) ?_ _
  rw [contMDiff_iff_contDiff, contDiff_iff_contDiffAt]
  intro z
  exact (contDiffAt_homogeneous (one_add_ne z)).comp z (contDiffAt_const.prodMk contDiffAt_id)

theorem contMDiffAt_coordinate {y : Sphere F} (h : y ≠ pole F) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, F) ∞ (coordinate (F := F)) y := by
  have hy : 1 - y.val.snd ≠ 0 := by
    have := inverse_snd_ne (coordinate y)
    rwa [inverse_coordinate h] at this
  have hc : ContDiffAt ℝ ∞ (fun v : V ↦ (1 - v.snd)⁻¹ • v.fst) y.val := by
    have hf : ContDiff ℝ ∞ (fun v : V ↦ v.fst) :=
      contDiff_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ F ℝ).contDiff
    have hs : ContDiff ℝ ∞ (fun v : V ↦ v.snd) :=
      contDiff_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ F ℝ).contDiff
    exact ((contDiff_const.sub hs).contDiffAt.inv hy).smul hf.contDiffAt
  exact hc.contMDiffAt.comp y (contMDiff_coe_sphere y)

end Smooth

section Manifold

variable [FiniteDimensional ℝ F]

variable (F) in
/-- A cutoff equal to one on the unit ball and supported in the ball of radius two. -/
def cutoff : ContDiffBump (0 : F) := ⟨1, 2, one_pos, one_lt_two⟩

theorem cutoff_denominator_ne (z : F) : cutoff F z ^ 2 + ‖z‖ ^ 2 ≠ 0 := by
  by_cases hz : z = 0
  · rw [hz, (cutoff F).one_of_mem_closedBall (mem_closedBall_self zero_le_one)]
    norm_num
  · have : 0 < ‖z‖ := norm_pos_iff.mpr hz
    positivity

/-- The inverse stereographic coordinate after the cutoff. -/
def truncated (z : F) : Sphere F :=
  ⟨homogeneous (cutoff F z) z,
    mem_sphere_zero_iff_norm.mpr (norm_homogeneous (cutoff_denominator_ne z))⟩

private theorem truncated_of_norm_lt_one {z : F} (h : ‖z‖ < 1) : truncated z = inverse z := by
  apply Subtype.ext
  change homogeneous _ _ = homogeneous _ _
  rw [(cutoff F).one_of_mem_closedBall (by simpa [cutoff] using h.le)]

private theorem truncated_of_two_le {z : F} (h : 2 ≤ ‖z‖) : truncated z = pole F := by
  apply Subtype.ext
  change homogeneous _ _ = _
  rw [(cutoff F).zero_of_le_dist (by simpa [cutoff] using h)]
  exact homogeneous_zero (norm_pos_iff.mp (by linarith))

private theorem contDiff_truncated : ContDiff ℝ ∞ fun z : F ↦ (truncated z).val := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have h : ContDiffAt ℝ ∞ (fun w : F ↦ (cutoff F w, w)) z :=
    (cutoff F).contDiffAt.prodMk contDiffAt_id
  exact ContDiffAt.comp (f := fun w : F ↦ (cutoff F w, w)) z
    (contDiffAt_homogeneous (cutoff_denominator_ne z)) h

open Classical in
/-- Collapse the complement of a coordinate ball to the pole. The coordinate is unchanged on the
unit ball, and the value is the pole outside the ball of radius two. -/
def collapse {X : Type} [TopologicalSpace X] (e : OpenPartialHomeomorph X F) (x : X) : Sphere F :=
  if x ∈ e.source then truncated (e x) else pole F

variable {X : Type} [TopologicalSpace X] (e : OpenPartialHomeomorph X F)

private theorem collapse_of_mem {x : X} (hx : x ∈ e.source) : collapse e x = truncated (e x) :=
  ite_eq_left hx

theorem collapse_of_norm_lt_one {x : X} (hx : x ∈ e.source) (h : ‖e x‖ < 1) :
    collapse e x = inverse (e x) :=
  (collapse_of_mem e hx).trans (truncated_of_norm_lt_one h)

/-- The preimage of the lower half sphere is the unit coordinate ball. -/
theorem mem_of_collapse_snd_neg {x : X} (h : (collapse e x).val.snd < 0) :
    x ∈ e.source ∧ ‖e x‖ < 1 := by
  by_cases hx : x ∈ e.source
  · rw [collapse_of_mem e hx] at h
    exact ⟨hx, norm_lt_one_of_snd_neg (cutoff F).nonneg (cutoff F).le_one h⟩
  · rw [collapse, ite_eq_right hx] at h
    exact absurd h (not_lt.mpr zero_le_one)

private theorem collapse_eq_pole {x : X} (h : x ∈ e.source → 2 ≤ ‖e x‖) :
    collapse e x = pole F := by
  by_cases hx : x ∈ e.source
  · exact (collapse_of_mem e hx).trans (truncated_of_two_le (h hx))
  · exact ite_eq_right hx

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X] [T2Space X]
  [IsManifold 𝓘(ℝ, E) ∞ X]
  {n : ℕ} [Fact (Module.finrank ℝ (WithLp 2 (F × ℝ)) = n + 1)]

/-- The collapse is smooth if the coordinate is smooth and its image contains the closed ball of
radius two. -/
theorem contMDiff_collapse (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ e e.source)
    (hb : closedBall (0 : F) 2 ⊆ e.target) : ContMDiff 𝓘(ℝ, E) (𝓡 n) ∞ (collapse e) := by
  refine ContMDiff.codRestrict_sphere (f := fun x ↦ (collapse e x).val) (fun x ↦ ?_) _
  by_cases hx : x ∈ e.source
  · refine (contDiff_truncated.contMDiff.contMDiffAt.comp x
      (he.contMDiffAt (e.open_source.mem_nhds hx))).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact congrArg Subtype.val (collapse_of_mem e hy)
  · have hc : IsCompact (e.symm '' closedBall 0 2) :=
      (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hb)
    have hn : x ∉ e.symm '' closedBall 0 2 := by
      rintro ⟨z, hz, rfl⟩
      exact hx (e.map_target (hb hz))
    refine (contMDiffAt_const (c := (pole F).val)).congr_of_eventuallyEq ?_
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hn] with y hy
    refine congrArg Subtype.val (collapse_eq_pole e fun hs ↦ ?_)
    by_contra! hlt
    exact hy ⟨e y, by simpa using hlt.le, e.left_inv hs⟩

end Manifold

end ComplexGeometry.SphereCollapse
