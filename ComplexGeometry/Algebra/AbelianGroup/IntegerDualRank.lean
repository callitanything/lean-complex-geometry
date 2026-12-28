module

public import ComplexGeometry.Algebra.AbelianGroup.IntegerDualQuotient
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Finiteness.Quotient

/-!
# Integral duals of finitely generated abelian groups of rank two
-/

public section

open Module

namespace ComplexGeometry

variable (G : Type*) [AddCommGroup G] [Module.Finite ℤ G]

theorem nonempty_integerDual_equiv_prod (h : Module.finrank ℤ G = 2) :
    Nonempty ((G →ₗ[ℤ] ℤ) ≃+ (ℤ × ℤ)) := by
  classical
  let Q := G ⧸ Submodule.torsion ℤ G
  let : Module.Finite ℤ Q := Module.Finite.quotient ℤ _
  have hQ : Module.finrank ℤ Q = 2 := by
    rw [finrank_quotient_eq_of_le_torsion le_rfl, h]
  have hp : Module.finrank ℤ (ℤ × ℤ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  obtain ⟨e⟩ : Nonempty (Q ≃ₗ[ℤ] (ℤ × ℤ)) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (hQ.trans hp.symm)
  obtain ⟨q⟩ := integerDual_torsionQuotient_equiv G
  exact ⟨q.symm.trans ((Module.finBasis ℤ Q).toDualEquiv.symm.trans e).toAddEquiv⟩

end ComplexGeometry
