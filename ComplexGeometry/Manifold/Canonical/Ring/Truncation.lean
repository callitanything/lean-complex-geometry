module

public import ComplexGeometry.Manifold.Canonical.Ring.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus
import ComplexGeometry.Manifold.Canonical.Coordinates.PowerBundle

/-!
# A dimension bound for finite truncations of the canonical ring

Taking all coefficients of bounded degree gives a linear injection.
-/

@[expose] public noncomputable section

open Function Polynomial Module Algebra
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

variable (E M) (N : ℕ)

/-- The subspace of polynomials of degree at most $N$ in the canonical ring. -/
def canonicalTruncation : Submodule ℂ (canonicalRing E M) where
  carrier := {s | s.val.natDegree ≤ N}
  zero_mem' := by
    simp
  add_mem' := by
    intro p q hp hq
    exact (natDegree_add_le _ _).trans (max_le hp hq)
  smul_mem' := by
    intro c p hp
    exact (natDegree_smul_le c p.val).trans hp

def canonicalCoefficients :
    (canonicalTruncation E M N) →ₗ[ℂ] ∀ i : Fin (N + 1), canonicalPower E M (i.val : ℤ) where
  toFun s i := ⟨s.val.val.coeff i.val, s.val.property i.val⟩
  map_add' := by
    intro p q
    ext i x
    simp
  map_smul' := by
    intro c p
    ext i x
    simp

theorem injective_canonicalCoefficients : Injective (canonicalCoefficients E M N) := by
  intro p q h
  apply Subtype.ext
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  by_cases hi : i ≤ N
  · have hh := congrFun h ⟨i, by omega⟩
    exact congrArg Subtype.val hh
  · have hp : p.val.val.natDegree < i := lt_of_le_of_lt p.property (by omega)
    have hq : q.val.val.natDegree < i := lt_of_le_of_lt q.property (by omega)
    rw [coeff_eq_zero_of_natDegree_lt hp, coeff_eq_zero_of_natDegree_lt hq]

variable [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M]

theorem moduleFinite_canonicalTruncation :
    Module.Finite ℂ (canonicalTruncation E M N) := by
  let (i : Fin (N + 1)) : FiniteDimensional ℂ (canonicalPower E M (i.val : ℤ)) :=
    finiteDimensional_canonicalPower E M (i.val : ℤ)
  exact Module.Finite.of_injective (canonicalCoefficients E M N) (injective_canonicalCoefficients E M N)

theorem finrank_canonicalTruncation_le :
    finrank ℂ (canonicalTruncation E M N) ≤ ∑ i : Fin (N + 1), plurigenus E M i := by
  let (i : Fin (N + 1)) : FiniteDimensional ℂ (canonicalPower E M (i.val : ℤ)) :=
    finiteDimensional_canonicalPower E M (i.val : ℤ)
  have hh := LinearMap.finrank_le_finrank_of_injective (injective_canonicalCoefficients E M N)
  rw [Module.finrank_pi_fintype] at hh
  simpa [plurigenus] using hh

end ComplexGeometry
