module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# An invertible endomorphism conjugate to its square on a line
-/

public section

open Function

namespace ComplexGeometry

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem apply_eq_self_of_square_intertwining (h : finrank K V = 1)
    (u v : V →ₗ[K] V) (hu : Injective u) (hv : Injective v)
    (he : ∀ x, u (v x) = v (u (u x))) (x : V) :
    u x = x := by
  obtain ⟨c, hc, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h u
  have hcomm (y : V) : v (u y) = u (v y) := by
    rw [hc]
    simp
  exact (hu (hv ((hcomm x).trans (he x)))).symm

end ComplexGeometry
