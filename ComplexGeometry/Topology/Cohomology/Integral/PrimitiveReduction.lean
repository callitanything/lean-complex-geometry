module

public import ComplexGeometry.Algebra.AbelianGroup.PrimitiveContent
public import ComplexGeometry.Topology.Period.Character.CochainCharacters

/-!
# The primitive class on an integral period line
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Singular

open ANNS.AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

theorem exists_primitive_multiple {b : SingularCohomology X ℤ 1} (hb : b ≠ 0) :
    ∃ (a : SingularCohomology X ℤ 1) (z : FirstHomology X) (d : ℤ),
      cohomologyOneEquiv X ℤ a z = 1 ∧ d ≠ 0 ∧ b = d • a := by
  let e := cohomologyOneEquiv X ℤ
  have h : e b ≠ 0 := (map_ne_zero_iff e e.injective).mpr hb
  obtain ⟨g,z,d,hg,hd,he⟩ := exists_primitive_integer_multiple h
  refine ⟨e.symm g,z,d,?_,hd,e.injective ?_⟩
  · change e (e.symm g) z = 1
    rw [AddEquiv.apply_symm_apply,hg]
  · rw [map_zsmul,AddEquiv.apply_symm_apply,he]

end ComplexGeometry.Singular
