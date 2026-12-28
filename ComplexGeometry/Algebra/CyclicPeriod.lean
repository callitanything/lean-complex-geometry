module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Ring.Int.Defs

/-!
# A nonzero period on a generator determines the elements of a cyclic group
-/

public section

open Function

namespace ComplexGeometry

variable {A : Type*} [AddCommGroup A] (w : A →+ ℤ) {u v : A}

theorem eq_of_mem_cyclic_of_period_eq
    (hv : v ∈ AddSubgroup.closure {u}) (h : w v = w u) (hn : w u ≠ 0) :
    v = u := by
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_closure_singleton.mp hv
  have hh : n * w u = 1 * w u := by simpa only [map_zsmul, Int.zsmul_eq_mul, one_mul] using h
  have hn1 : n = 1 := mul_right_cancel₀ hn hh
  simp only [hn1, one_zsmul]

end ComplexGeometry
