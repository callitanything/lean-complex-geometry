module

import ComplexGeometry.Analysis.Lattice.Affine.PlaneAffine
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Vertical increments of a holomorphic function on the plane squared
-/

public section

namespace ComplexGeometry

theorem exists_vertical_slope (L M : Submodule ℤ ℂ)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    {f : ℂ × ℂ → ℂ} (hf : Differentiable ℂ f) {n : ℕ} (hn : 0 < n)
    (h : ∀ v ∈ L, ∀ z w : ℂ, f (z, w + n • v) - f (z, w) ∈ M) :
    ∃ c : ℂ, (∀ z w : ℂ, f (z, w) = c * w + f (z, 0)) ∧ ∀ v ∈ L, n • (c * v) ∈ M := by
  classical
  let : Module.Free ℤ L := ZLattice.module_free ℝ L
  let : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let β := Module.finBasisOfFinrankEq ℤ L
    (show Module.finrank ℤ L = 2 by rw [ZLattice.rank ℝ L, Complex.finrank_real_complex])
  let a : L := β 0
  have ha : (a : ℂ) ≠ 0 := by
    intro he
    exact β.ne_zero 0 (Subtype.ext he)
  have hd (z : ℂ) : Differentiable ℂ (fun w : ℂ ↦ f (z, w)) := by
    apply hf.comp
    fun_prop
  choose c hc hcm using fun z : ℂ ↦ affine_of_plane_periods L M (hd z) hn (h · · z)
  let d : ℂ → M := fun z ↦ ⟨f (z, n • (a : ℂ)) - f (z, 0), by simpa using h a a.property z 0⟩
  have hdcont : Continuous d := by
    apply Continuous.subtype_mk
    exact (hf.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (hf.continuous.comp (continuous_id.prodMk continuous_const))
  have hconstant (z : ℂ) : d z = d 0 := (isPreconnected_range hdcont).subsingleton
    (Set.mem_range_self z) (Set.mem_range_self 0)
  have hnzero : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hna : n • (a : ℂ) ≠ 0 := by simpa [nsmul_eq_mul] using mul_ne_zero hnzero ha
  have heq (z : ℂ) : c z = c 0 := by
    apply mul_right_cancel₀ hna
    have he := congrArg Subtype.val (hconstant z)
    change f (z, n • (a : ℂ)) - f (z, 0) =
      f (0, n • (a : ℂ)) - f (0, 0) at he
    rw [hc z, hc 0] at he
    simpa using he
  refine ⟨c 0, ?_, hcm 0⟩
  intro z w
  simpa [heq z] using hc z w

end ComplexGeometry
