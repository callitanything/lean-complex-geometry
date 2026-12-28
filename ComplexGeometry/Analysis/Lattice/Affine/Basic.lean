module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Holomorphic maps with lattice periods modulo a lattice

Continuity and discreteness make the translation increments constant.
The derivative is then periodic and hence constant by Liouville's theorem.
-/

public section

open Module Function Set
open scoped ContDiff Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- A holomorphic function with constant increments along a sublattice is affine. -/
theorem affine_of_constant_increments (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    {f : E → E} (hf : ContDiff ℂ ∞ f) {m : ℕ} (hm : 0 < m)
    (hinc : ∀ v ∈ L, ∀ z, f (z + m • v) - f z = f (m • v) - f 0) :
    ∀ z, f z = fderiv ℂ f 0 z + f 0 := by
  have hf' : Differentiable ℂ f := hf.differentiable (by simp)
  have hper (v : E) (hv : v ∈ L) (z : E) :
      fderiv ℂ f (z + m • v) = fderiv ℂ f z := by
    have hs : (fun z ↦ f (z + m • v)) = fun z ↦ f z + (f (m • v) - f 0) := by
      funext z
      have hz := hinc v hv z
      have := congrArg (fun t : E ↦ t + f z) hz
      simpa [sub_add_cancel, add_comm] using this
    have hd := congrArg (fun q : E → E ↦ fderiv ℂ q z) hs
    have hdL := fderiv_comp z (hf' (z + m • v)) (differentiableAt_id.add_const (m • v))
    change fderiv ℂ (fun z ↦ f (z + m • v)) z = _ at hdL
    simp only [fderiv_add_const, fderiv_id, ContinuousLinearMap.comp_id] at hdL
    rw [hdL, fderiv_add_const] at hd
    exact hd
  have hdf : ContDiff ℂ 1 (fderiv ℂ f) := hf.fderiv_right (by simp)
  let G : E → (E →L[ℂ] E) := fun z ↦ fderiv ℂ f (m • z)
  have hscale : Differentiable ℂ (fun z : E ↦ m • z) := by
    have hs : (fun z : E ↦ m • z) = ((m : ℂ) • (id : E → E)) := by
      funext z
      simp only [Pi.smul_apply, id_eq, Nat.cast_smul_eq_nsmul]
    rw [hs]
    exact differentiable_id.const_smul (m : ℂ)
  have hG : Differentiable ℂ G := (hdf.differentiable (by simp)).comp hscale
  have hGrange : IsCompact (range G) := by
    let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    apply IsZLattice.isCompact_range_of_periodic L G hG.continuous
    intro z v hv
    change fderiv ℂ f (m • (z + v)) = fderiv ℂ f (m • z)
    rw [smul_add]
    exact hper v hv (m • z)
  have hGc (z : E) : G z = G 0 := hG.apply_eq_apply_of_bounded hGrange.isBounded z 0
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hderiv (z : E) : fderiv ℂ f z = fderiv ℂ f 0 := by
    have hh := hGc ((m : ℂ)⁻¹ • z)
    simpa only [G, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hm0,
      one_smul, smul_zero] using hh
  let A : E → E := fun z ↦ fderiv ℂ f 0 z + f 0
  have hA : Differentiable ℂ A := (fderiv ℂ f 0).differentiable.add_const _
  have hfA : f = A := by
    apply eq_of_fderiv_eq hf' hA ?_ 0 ?_
    · intro z
      simpa [A, fderiv_add_const] using hderiv z
    · simp [A]
  exact congrFun hfA

theorem affine_of_lattice_periods_to (L M : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    {f : E → E} (hf : ContDiff ℂ ∞ f) {m : ℕ} (hm : 0 < m)
    (h : ∀ v ∈ L, ∀ z, f (z + m • v) - f z ∈ M) :
    (∀ z, f z = fderiv ℂ f 0 z + f 0) ∧ (∀ v ∈ L, m • fderiv ℂ f 0 v ∈ M) := by
  classical
  have hinc (v : E) (hv : v ∈ L) (z : E) :
      f (z + m • v) - f z = f (m • v) - f 0 := by
    let k : E → M := fun z ↦ ⟨f (z + m • v) - f z, h v hv z⟩
    have hk : Continuous k := ((hf.continuous.comp (continuous_id.add continuous_const)).sub
      hf.continuous).subtype_mk _
    have hconn : IsPreconnected (k '' univ) := isPreconnected_univ.image k hk.continuousOn
    have heq : k z = k 0 := hconn.subsingleton ⟨z, mem_univ _, rfl⟩ ⟨0, mem_univ _, rfl⟩
    simpa [k] using congrArg Subtype.val heq
  have hval := affine_of_constant_increments L hf hm hinc
  refine ⟨hval, ?_⟩
  intro v hv
  have hv' := h v hv 0
  simp only [zero_add] at hv'
  rw [hval (m • v)] at hv'
  simpa only [map_nsmul, add_sub_cancel_right] using hv'

theorem affine_of_lattice_periods (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {f : E → E} (hf : ContDiff ℂ ∞ f) {m : ℕ} (hm : 0 < m)
    (h : ∀ v ∈ L, ∀ z, f (z + m • v) - f z ∈ L) :
    (∀ z, f z = fderiv ℂ f 0 z + f 0) ∧ (∀ v ∈ L, m • fderiv ℂ f 0 v ∈ L) :=
  affine_of_lattice_periods_to L L hf hm h

end ComplexGeometry
