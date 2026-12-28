module

public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Detection of a cyclic kernel by a projection
-/

public section

open Function

namespace ComplexGeometry

variable {K X Y B : Type*} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup B] [Module K B] {f : X →ₗ[K] Y} {g : X →ₗ[K] B} {u : X}

theorem projection_ne_zero_of_ker_eq_span
    (hk : LinearMap.ker f = Submodule.span K {u})
    (hz : ∃ z : X, f z = 0 ∧ g z ≠ 0) :
    g u ≠ 0 := by
  obtain ⟨z, hfz, hgz⟩ := hz
  have hz' : z ∈ Submodule.span K {u} := by rw [← hk]; exact hfz
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz'
  intro hu
  apply hgz
  rw [map_smul, hu, smul_zero]

theorem eq_zero_of_ker_eq_span
    (hk : LinearMap.ker f = Submodule.span K {u}) (hg : g u ≠ 0)
    {z : X} (hfz : f z = 0) (hgz : g z = 0) :
    z = 0 := by
  have hz' : z ∈ Submodule.span K {u} := by rw [← hk]; exact hfz
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz'
  rw [map_smul] at hgz
  have hc : c = 0 := by
    by_contra hc
    apply hg
    have hh := congrArg (fun x : B ↦ c⁻¹ • x) hgz
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_zero] using hh
  rw [hc, zero_smul]

end ComplexGeometry
