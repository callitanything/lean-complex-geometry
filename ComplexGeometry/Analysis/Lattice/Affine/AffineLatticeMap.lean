module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Liouville

/-!
# Affine maps between vector spaces of different dimensions with lattice differences
-/

public section

open Module Function Set
open scoped ContDiff Topology

namespace ComplexGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

omit [FiniteDimensional ℂ F] in
theorem affine_of_lattice_increments {f : E → F} (hf : ContDiff ℂ ∞ f)
    (hinc : ∀ v ∈ L, ∀ z, f (z + v) - f z = f v - f 0) :
    ∀ z, f z = fderiv ℂ f 0 z + f 0 := by
  have hf' : Differentiable ℂ f := hf.differentiable (by simp)
  have hper (v : E) (hv : v ∈ L) (z : E) :
      fderiv ℂ f (z + v) = fderiv ℂ f z := by
    have hs : (fun z ↦ f (z + v)) = fun z ↦ f z + (f v - f 0) := by
      funext z
      have hz := hinc v hv z
      have hh := congrArg (fun t : F ↦ t + f z) hz
      simpa [sub_add_cancel, add_comm] using hh
    have hd := congrArg (fun q : E → F ↦ fderiv ℂ q z) hs
    have hdL := fderiv_comp z (hf' (z + v)) (differentiableAt_id.add_const v)
    change fderiv ℂ (fun z ↦ f (z + v)) z = _ at hdL
    simp only [fderiv_add_const, fderiv_id, ContinuousLinearMap.comp_id] at hdL
    rw [hdL, fderiv_add_const] at hd
    exact hd
  have hdf : ContDiff ℂ 1 (fderiv ℂ f) := hf.fderiv_right (by simp)
  have hcompact : IsCompact (range (fderiv ℂ f)) := by
    let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    apply IsZLattice.isCompact_range_of_periodic L _ hdf.continuous
    intro z v hv
    exact hper v hv z
  have hderiv (z : E) : fderiv ℂ f z = fderiv ℂ f 0 :=
    (hdf.differentiable (by simp)).apply_eq_apply_of_bounded hcompact.isBounded z 0
  let A : E → F := fun z ↦ fderiv ℂ f 0 z + f 0
  have hA : Differentiable ℂ A := (fderiv ℂ f 0).differentiable.add_const _
  have hfA : f = A := by
    apply eq_of_fderiv_eq hf' hA ?_ 0 ?_
    · intro z
      simpa [A, fderiv_add_const] using hderiv z
    · simp [A]
  exact congrFun hfA

omit [FiniteDimensional ℂ F] in
theorem affine_of_lattice_differences (K : Submodule ℤ F) [DiscreteTopology K]
    {f : E → F} (hf : ContDiff ℂ ∞ f)
    (h : ∀ v ∈ L, ∀ z, f (z + v) - f z ∈ K) :
    (∀ z, f z = fderiv ℂ f 0 z + f 0) ∧ ∀ v ∈ L, fderiv ℂ f 0 v ∈ K := by
  classical
  have hinc (v : E) (hv : v ∈ L) (z : E) : f (z + v) - f z = f v - f 0 := by
    let k : E → K := fun z ↦ ⟨f (z + v) - f z, h v hv z⟩
    have hk : Continuous k := ((hf.continuous.comp (continuous_id.add continuous_const)).sub
      hf.continuous).subtype_mk _
    have hconn : IsPreconnected (k '' univ) := isPreconnected_univ.image k hk.continuousOn
    have heq : k z = k 0 := hconn.subsingleton ⟨z, mem_univ _, rfl⟩ ⟨0, mem_univ _, rfl⟩
    simpa [k] using congrArg Subtype.val heq
  have hval := affine_of_lattice_increments L hf hinc
  refine ⟨hval, ?_⟩
  intro v hv
  have hv' := h v hv 0
  simp only [zero_add] at hv'
  rw [hval v] at hv'
  simpa only [add_sub_cancel_right] using hv'

end ComplexGeometry
