module

public import ComplexGeometry.Surface.Bielliptic.Group.Data

/-!
# Invariance of vertical torsion under the affine identifications
-/

@[expose] public noncomputable section

open Function

namespace ComplexGeometry.BiellipticData

variable {n m : ℕ} {d : BiellipticData n m}

theorem Related.fiber_torsion {x y : ℂ × ℂ} (h : d.Related x y) (hx : m • x.2 ∈ d.fiber) :
    m • y.2 ∈ d.fiber := by
  obtain ⟨k,l,h⟩ := h
  have hr : d.c ^ k * (m • x.2) ∈ d.fiber := by
    clear h
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ',mul_assoc]
      exact d.preserves _ ih
  have hv : m • (l • d.v) ∈ d.fiber := by
    rw [smul_comm]
    exact d.fiber.nsmul_mem ((d.period m).mpr dvd_rfl) _
  have ht : m • (d.transform k l x).2 ∈ d.fiber := by
    change m • (d.c ^ k * x.2 + l • d.v) ∈ d.fiber
    rw [smul_add,← mul_smul_comm]
    exact d.fiber.add_mem hr hv
  have hh : (d.transform k l x).2 - y.2 ∈ d.fiber := h.2
  have h' := d.fiber.sub_mem ht (d.fiber.nsmul_mem hh m)
  simpa only [smul_sub,sub_sub_cancel] using h'

end ComplexGeometry.BiellipticData
