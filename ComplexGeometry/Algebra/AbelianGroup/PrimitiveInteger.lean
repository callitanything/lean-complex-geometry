module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# A primitive integral functional on a group of positive finite rank
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module

theorem exists_integer_functional_eq_one (G : Type*) [AddCommGroup G] [m : Module ℤ G] [Module.Finite ℤ G]
    (h : 0 < finrank ℤ G) :
    ∃ (f : G →+ ℤ) (z : G), f z = 1 := by
  cases Subsingleton.elim (AddCommGroup.toIntModule G) m
  let Q := G ⧸ Submodule.torsion ℤ G
  let : Module.Finite ℤ Q := Module.Finite.quotient ℤ _
  have hQ : 0 < finrank ℤ Q := by
    rwa [finrank_quotient_eq_of_le_torsion le_rfl]
  let e := finBasis ℤ Q
  let i : Fin (finrank ℤ Q) := ⟨0,hQ⟩
  obtain ⟨z,hz⟩ := (Submodule.torsion ℤ G).mkQ_surjective (e i)
  refine ⟨((e.coord i).comp (Submodule.torsion ℤ G).mkQ).toAddMonoidHom,z,?_⟩
  change e.coord i ((Submodule.torsion ℤ G).mkQ z) = 1
  rw [hz]
  simp

end ComplexGeometry
