module
public import ComplexGeometry.Manifold.Function.HolomorphicLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import ComplexGeometry.Manifold.Function.Basic
public import Mathlib.Geometry.Manifold.Complex
public import Mathlib.Topology.ContinuousMap.Basic

/-! # Weighted moduli of local holomorphic functions -/

public section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open ANNS.LineClass
namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]

/-- On a nonvanishing locus a weighted product of moduli is a holomorphic modulus. -/
theorem local_norm_rpow_product {U : Set X} (hU : IsOpen U) {f g : X → ℂ}
    (hf : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ f U)
    (hg : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ g U)
    (hnf : ∀ y ∈ U, f y ≠ 0) (hng : ∀ y ∈ U, g y ≠ 0)
    (r s : ℝ) {x : X} (hx : x ∈ U) :
    ∃ F : X → ℂ, (∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ) F y) ∧
      (∀ᶠ y in 𝓝 x, ‖f y‖ ^ r * ‖g y‖ ^ s = ‖F y‖) := by
  obtain ⟨V,a,hxV,_,ha,hea⟩ := exists_local_holomorphic_log hU hf hnf hx
  obtain ⟨W,b,hxW,_,hb,heb⟩ := exists_local_holomorphic_log hU hg hng hx
  let F : X → ℂ := fun y ↦ Complex.exp ((r : ℂ) * (a y * period) + (s : ℂ) * (b y * period))
  refine ⟨F, ?_, ?_⟩
  · filter_upwards [V.isOpen.mem_nhds hxV, W.isOpen.mem_nhds hxW] with y hyV hyW
    have had := (ha y hyV).contMDiffAt (V.isOpen.mem_nhds hyV)
    have hbd := (hb y hyW).contMDiffAt (W.isOpen.mem_nhds hyW)
    apply Complex.differentiable_exp.differentiableAt.comp_mdifferentiableAt
    have ha' : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ) (fun z ↦ (r : ℂ) * (a z * period)) y :=
      mdifferentiableAt_const.mul ((had.mdifferentiableAt (by simp)).mul mdifferentiableAt_const)
    have hb' : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ) (fun z ↦ (s : ℂ) * (b z * period)) y :=
      mdifferentiableAt_const.mul ((hbd.mdifferentiableAt (by simp)).mul mdifferentiableAt_const)
    exact ha'.add hb'
  · filter_upwards [V.isOpen.mem_nhds hxV, W.isOpen.mem_nhds hxW] with y hyV hyW
    rw [← hea y hyV, ← heb y hyW]
    simp only [Exp, Units.val_mk0, Complex.norm_exp, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Real.exp_add, F]
    rw [mul_comm r, mul_comm s, Real.exp_mul, Real.exp_mul]

/-- A continuous function represented by positive weighted local holomorphic moduli
is constant once it is positive somewhere. -/
theorem constant_of_local_weighted_norm [IsManifold 𝓘(ℂ,E) ∞ X]
    [CompactSpace X] [PreconnectedSpace X] (V : X → Opens X)
    (hV : ∀ x, x ∈ V x) (u v : ∀ i, HolomorphicFunction E (V i))
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (H : C(X, ℝ))
    (heq : ∀ i (y : V i), H y = ‖u i y‖ ^ r * ‖v i y‖ ^ s)
    (hp : ∃ x, 0 < H x) : ∀ x y, H x = H y := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMaxOn ⟨p,mem_univ p⟩ H.continuous.continuousOn
  have hapos : 0 < H a := lt_of_lt_of_le hp (ha (mem_univ p))
  let A : Set X := {x | H x = H a}
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    change H x = H a at hx
    let q : V x := ⟨x,hV x⟩
    have hqx : 0 < H q := by change 0 < H x; rw [hx]; exact hapos
    have hqu : u x q ≠ 0 := by
      intro hz
      rw [heq x q, hz, norm_zero, Real.zero_rpow hr.ne', zero_mul] at hqx
      exact (lt_irrefl 0) hqx
    have hqv : v x q ≠ 0 := by
      intro hz
      rw [heq x q, hz, norm_zero, Real.zero_rpow hs.ne', mul_zero] at hqx
      exact (lt_irrefl 0) hqx
    let W : Set (V x) := {y | u x y ≠ 0 ∧ v x y ≠ 0}
    have hWo : IsOpen W := (isClosed_eq (u x).contMDiff.continuous continuous_const).isOpen_compl.inter
      (isClosed_eq (v x).contMDiff.continuous continuous_const).isOpen_compl
    have hqW : q ∈ W := ⟨hqu,hqv⟩
    obtain ⟨F,hF,hprod⟩ := local_norm_rpow_product hWo
      (u x).contMDiff.contMDiffOn (v x).contMDiff.contMDiffOn
      (fun y hy ↦ hy.1) (fun y hy ↦ hy.2) r s hqW
    have hloc : ∀ᶠ y : V x in 𝓝 q, H y = ‖F y‖ := by
      filter_upwards [hprod] with y hy
      exact (heq x y).trans hy
    have hmax : IsLocalMax (norm ∘ F) q := by
      filter_upwards [hloc] with y hy
      change ‖F y‖ ≤ ‖F q‖
      rw [← hy, ← hloc.self_of_nhds]
      exact (ha (mem_univ y.val)).trans_eq hx.symm
    have hc := Complex.norm_eventually_eq_of_mdifferentiableAt_of_isLocalMax hF hmax
    rw [← (V x).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq q]
    change ∀ᶠ y : V x in 𝓝 q, H y.val = H a
    filter_upwards [hloc,hc] with y hy hc'
    exact hy.trans (hc'.trans (hloc.self_of_nhds.symm.trans hx))
  have hall : A = univ := (show IsClopen A from ⟨isClosed_eq H.continuous continuous_const,hAo⟩).eq_univ ⟨a,rfl⟩
  intro x y
  have hx : x ∈ A := hall.symm ▸ mem_univ x
  have hy : y ∈ A := hall.symm ▸ mem_univ y
  exact hx.trans hy.symm

/-- A balanced pair of positive multipliers cancels over every integral power. -/
theorem balanced_norm_product {a b A B r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : 0 < A) (hB : 0 < B) (hbalance : A ^ r * B ^ s = 1) (n : ℤ) :
    (A ^ n * a) ^ r * (B ^ n * b) ^ s = a ^ r * b ^ s := by
  rw [Real.mul_rpow (zpow_nonneg hA.le _) ha,
    Real.mul_rpow (zpow_nonneg hB.le _) hb,
    ← Real.rpow_zpow_comm hA.le, ← Real.rpow_zpow_comm hB.le]
  calc
    _ = ((A ^ r * B ^ s) ^ n) * (a ^ r * b ^ s) := by rw [mul_zpow]; ring
    _ = _ := by rw [hbalance, one_zpow, one_mul]

open Set TopologicalSpace
open scoped Topology

/-- Local weighted norms with balanced integral transitions glue continuously. -/
theorem exists_glued_weighted_norm {X : Type*} [TopologicalSpace X]
    (V : X → Opens X) (hV : ∀ x, x ∈ V x)
    (u v : ∀ i, V i → ℂ) (hu : ∀ i, Continuous (u i)) (hv : ∀ i, Continuous (v i))
    (A B r s : ℝ) (hA : 0 < A) (hB : 0 < B) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hn : ∀ i j, (V i ⊓ V j : Opens X) → ℤ)
    (huv : ∀ i j (y : (V i ⊓ V j : Opens X)),
      ‖u j (Opens.inclusion inf_le_right y)‖ = A ^ hn i j y * ‖u i (Opens.inclusion inf_le_left y)‖ ∧
      ‖v j (Opens.inclusion inf_le_right y)‖ = B ^ hn i j y * ‖v i (Opens.inclusion inf_le_left y)‖)
    (hbalance : A ^ r * B ^ s = 1) :
    ∃ H : C(X, ℝ), ∀ i (y : V i), H y = ‖u i y‖ ^ r * ‖v i y‖ ^ s := by
  let φ : ∀ i, C(V i, ℝ) := fun i ↦ ⟨fun y ↦ ‖u i y‖ ^ r * ‖v i y‖ ^ s,
    ((hu i).norm.rpow_const (fun _ ↦ Or.inr hr)).mul
      ((hv i).norm.rpow_const (fun _ ↦ Or.inr hs))⟩
  have hφ : ∀ i j x (hi : x ∈ V i) (hj : x ∈ V j), φ i ⟨x,hi⟩ = φ j ⟨x,hj⟩ := by
    intro i j x hi hj
    let y : (V i ⊓ V j : Opens X) := ⟨x,hi,hj⟩
    have h := huv i j y
    change ‖u i ⟨x,hi⟩‖ ^ r * ‖v i ⟨x,hi⟩‖ ^ s =
      ‖u j ⟨x,hj⟩‖ ^ r * ‖v j ⟨x,hj⟩‖ ^ s
    rw [h.1, h.2, balanced_norm_product (norm_nonneg _) (norm_nonneg _) hA hB hbalance]
  have hcover : ∀ x : X, ∃ i, (V i : Set X) ∈ 𝓝 x :=
    fun x ↦ ⟨x,(V x).isOpen.mem_nhds (hV x)⟩
  refine ⟨ContinuousMap.liftCover (fun i ↦ (V i : Set X)) φ hφ hcover, ?_⟩
  intro i y
  exact ContinuousMap.liftCover_coe (S := fun i ↦ (V i : Set X))
    (φ := φ) (hφ := hφ) (hS := hcover) y

/-- Balanced multipliers are impossible when the local sections have a common
nonzero point and one of them has a zero. -/
theorem no_balance_of_weighted_sections [IsManifold 𝓘(ℂ,E) ∞ X]
    [CompactSpace X] [PreconnectedSpace X] (V : X → Opens X)
    (hV : ∀ x, x ∈ V x) (u v : ∀ i, HolomorphicFunction E (V i))
    (A B r s : ℝ) (hA : 0 < A) (hB : 0 < B) (hr : 0 < r) (hs : 0 < s)
    (n : ∀ i j, (V i ⊓ V j : Opens X) → ℤ)
    (ht : ∀ i j (y : (V i ⊓ V j : Opens X)),
      ‖u j (Opens.inclusion inf_le_right y)‖ = A ^ n i j y * ‖u i (Opens.inclusion inf_le_left y)‖ ∧
      ‖v j (Opens.inclusion inf_le_right y)‖ = B ^ n i j y * ‖v i (Opens.inclusion inf_le_left y)‖)
    (x y : X) (hx : u x ⟨x,hV x⟩ ≠ 0 ∧ v x ⟨x,hV x⟩ ≠ 0)
    (hy : u y ⟨y,hV y⟩ = 0) : A ^ r * B ^ s ≠ 1 := by
  intro hb
  obtain ⟨H,hH⟩ := exists_glued_weighted_norm V hV (fun i ↦ u i) (fun i ↦ v i)
    (fun i ↦ (u i).contMDiff.continuous) (fun i ↦ (v i).contMDiff.continuous)
    A B r s hA hB hr.le hs.le n ht hb
  have hpos : 0 < H x := by
    rw [hH x ⟨x,hV x⟩]
    exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx.1) _)
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx.2) _)
  have hz : H y = 0 := by rw [hH y ⟨y,hV y⟩,hy,norm_zero,Real.zero_rpow hr.ne',zero_mul]
  have hc := constant_of_local_weighted_norm V hV u v r s hr hs H hH ⟨x,hpos⟩ x y
  rw [hz] at hc
  exact hpos.ne' hc

end ComplexGeometry
