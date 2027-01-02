module

import ComplexGeometry.Surface.Period.Pointwise.Orientation
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.TwoForm
public import Mathlib.Analysis.RCLike.Extend
public import ComplexGeometry.Surface.Period.Pointwise.Trace
public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.LinearAlgebra.Complex.Orientation
import Mathlib.Algebra.Order.Ring.Star

/-!
# Two-forms orthogonal to a positive form

Let `ω` and `β` be real two-forms on a complex plane which are invariant under multiplication by
`i`, and let `ω` be positive. If `β ∧ ω = 0`, then the trace of `β` with respect to `ω` is zero.
-/

public noncomputable section

open ContinuousAlternatingMap Complex Module TauCeti

namespace ComplexGeometry.SurfaceAnalysis.Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {ω β : E [⋀^Fin 2]→L[ℝ] ℝ}

set_option backward.isDefEq.respectTransparency false

omit [FiniteDimensional ℂ E] in
private theorem map_smul_smul (α : E [⋀^Fin 2]→L[ℝ] ℝ) (c : ℝ) (u v : E) :
    α ![c • u, c • v] = c ^ 2 * α ![u, v] := by
  have h₁ := (firstSlot α (c • v)).map_smul c u
  have h₂ := (firstSlot α u).map_smul c v
  change α ![c • u, c • v] = c * α ![u, c • v] at h₁
  change α ![c • v, u] = c * α ![v, u] at h₂
  rw [h₁, apply_vecCons_swap α _ u, h₂, apply_vecCons_swap α _ v]
  ring

/-- A positive form has an orthogonal complex basis. -/
private theorem exists_orthogonal_basis (h : finrank ℂ E = 2)
    (hω : ∀ v : E, v ≠ 0 → 0 < ω ![v, I • v]) :
    ∃ b : Basis (Fin 2) ℂ E, ω ![b 0, b 1] = 0 ∧ ω ![b 0, I • b 1] = 0 := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let L : E →ₗ[ℂ] ℂ := Module.Dual.extendRCLike (𝕜 := ℂ) (firstSlot ω u)
  have hre (v : E) : (L v).re = firstSlot ω u v :=
    Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) (firstSlot ω u) v
  have hk : LinearMap.ker L ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [h, finrank_self]; norm_num)
  obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hz {w : E} (hw : L w = 0) : firstSlot ω u w = 0 := by rw [← hre, hw, Complex.zero_re]
  have hI {w : E} (hw : L w = 0) : L (I • w) = 0 := by rw [LinearMap.map_smul, hw, smul_zero]
  have h₁ : firstSlot ω u v = 0 := hz hv
  have h₂ : firstSlot ω u (I • v) = 0 := hz (hI hv)
  have hup : L u ≠ 0 := by
    intro h0
    have := hω u hu
    rw [apply_vecCons_swap] at this
    change 0 < -firstSlot ω u (I • u) at this
    rw [hz (hI h0)] at this
    simp at this
  have hli : LinearIndependent ℂ ![u, v] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hs := congrArg L hst
    rw [LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul, show L v = 0 from hv, smul_zero,
      add_zero, LinearMap.map_zero, smul_eq_mul] at hs
    have hs₀ := (mul_eq_zero.mp hs).resolve_right hup
    rw [hs₀, zero_smul, zero_add] at hst
    exact ⟨hs₀, (smul_eq_zero.mp hst).resolve_right hv₀⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [h])
  have hb : ⇑b = ![u, v] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine ⟨b, ?_, ?_⟩
  · rw [hb]
    change ω ![u, v] = 0
    rw [apply_vecCons_swap]
    exact neg_eq_zero.mpr h₁
  · rw [hb]
    change ω ![u, I • v] = 0
    rw [apply_vecCons_swap]
    exact neg_eq_zero.mpr h₂

/-- The square of a positive invariant form is positive for the complex orientation. -/
theorem Invariant.square_pos (hi : Invariant ω) (h : finrank ℂ E = 2)
    (hω : ∀ v : E, v ≠ 0 → 0 < ω ![v, I • v]) (c : Basis (Fin 4) ℝ E)
    (hc : c.orientation = Orientation.reindex ℝ E
      (finCongr (show 2 * finrank ℂ E = 4 by omega)) (complexOrientation E)) :
    0 < wedgePow ω 2 c := by
  obtain ⟨b, h₁, h₂⟩ := exists_orthogonal_basis h hω
  have hor : (realBasis b).orientation = c.orientation := (realBasis_orientation b h).trans hc.symm
  have hpos := ((realBasis b).orientation_eq_iff_det_pos c).1 hor
  rw [eval_realBasis _ (realBasis b)]
  refine mul_pos ?_ hpos
  rw [realBasis_apply, hi.square, h₁, h₂]
  have := mul_pos (hω _ (b.ne_zero 0)) (hω _ (b.ne_zero 1))
  linarith

/-- An invariant form whose product with a positive form is zero has trace zero in a suitable real
spanning family. -/
theorem Invariant.exists_trace_eq_zero (hβ : Invariant β) (hi : Invariant ω)
    (h : finrank ℂ E = 2) (hω : ∀ v : E, v ≠ 0 → 0 < ω ![v, I • v])
    (hw : pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      β ω = 0) :
    ∃ e : Fin 4 → E, (∀ l : E →ₗ[ℝ] ℝ, (∀ i, l (e i) = 0) → l = 0) ∧
      ∑ i, β ![e i, I • e i] = 0 := by
  obtain ⟨b, h₁, h₂⟩ := exists_orthogonal_basis h hω
  set u := b 0
  set v := b 1
  have hp := hω u (b.ne_zero 0)
  have hq := hω v (b.ne_zero 1)
  set p := ω ![u, I • u]
  set q := ω ![v, I • v]
  have hsum : β ![u, I • u] * q + β ![v, I • v] * p = 0 := by
    have hz := DFunLike.congr_fun hw ![u, I • u, v, I • v]
    rw [pairedWedge_mul_apply_two_two, hi u v, hi.mixed, h₁, h₂] at hz
    simpa using hz
  have hr (w : E) (a : ℝ) : β ![a • w, I • a • w] = a ^ 2 * β ![w, I • w] := by
    rw [smul_comm I a w, map_smul_smul]
  have hr' (w : E) (a : ℝ) : β ![a • I • w, I • a • I • w] = a ^ 2 * β ![w, I • w] := by
    rw [smul_comm I a, map_smul_smul, hβ w (I • w)]
  refine ⟨![√q • u, √q • I • u, √p • v, √p • I • v], fun l hl ↦ ?_, ?_⟩
  · have hq' : √q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
    have hp' : √p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    have hz {a : ℝ} (ha : a ≠ 0) {w : E} (hw : l (a • w) = 0) : l w = 0 := by
      rw [map_smul, smul_eq_mul] at hw
      exact (mul_eq_zero.mp hw).resolve_left ha
    refine (realBasis b).ext fun i ↦ ?_
    rw [realBasis_apply, LinearMap.zero_apply]
    fin_cases i
    · exact hz hq' (hl 0)
    · exact hz hq' (hl 1)
    · exact hz hp' (hl 2)
    · exact hz hp' (hl 3)
  · rw [Fin.sum_univ_four]
    change β ![√q • u, I • √q • u] + β ![√q • I • u, I • √q • I • u] +
      β ![√p • v, I • √p • v] + β ![√p • I • v, I • √p • I • v] = 0
    rw [hr, hr', hr, hr', Real.sq_sqrt hq.le, Real.sq_sqrt hp.le]
    linarith

end ComplexGeometry.SurfaceAnalysis.Pointwise
