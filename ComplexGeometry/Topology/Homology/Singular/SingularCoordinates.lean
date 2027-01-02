module

public import ComplexGeometry.Topology.Homology.Singular.SingularSimplices
public import ComplexGeometry.Topology.Homology.Singular.SingularQuotient
public import ComplexGeometry.Topology.Homology.Singular.SimplicialChains

/-!
# Integral singular chains in dimensions zero, one and two

Identify the generators of the simplicial chain complex with points,
parametrized edges and singular triangles. In these coordinates the two
differentials are the endpoint difference and the alternating face sum.
-/

public noncomputable section

open CategoryTheory Simplicial Function unitInterval

namespace ComplexGeometry.Singular

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The singular chain complex of `X` with integer coefficients, formed from its singular
simplicial set. -/
abbrev chains (X : Type u) [TopologicalSpace X] :=
  (singularSet X).chainComplex integerCoefficients.{u}

@[expose] def relabel {A B : Type u} (e : A ≃ B) :
    FreeAddCommGroup A ≃+ FreeAddCommGroup B where
  toFun := FreeAddCommGroup.map e
  invFun := FreeAddCommGroup.map e.symm
  left_inv x := by
    rw [← FreeAddCommGroup.map_comp_apply, e.symm_comp_self, FreeAddCommGroup.map_id]
    rfl
  right_inv x := by
    rw [← FreeAddCommGroup.map_comp_apply, e.self_comp_symm, FreeAddCommGroup.map_id]
    rfl
  map_add' := map_add _

/-- Read the chain complex at degree `n` in terms of the indicated labels. -/
@[expose] def coordinates {n : ℕ} {A : Type u} (e : (singularSet X) _⦋n⦌ ≃ A) :
    (chains X).X n ≃+ FreeAddCommGroup A :=
  (exists_chain_equiv.{u, 0} (singularSet X) n).choose.symm.trans (relabel e)

theorem coordinates_generator {n : ℕ} {A : Type u} (e : (singularSet X) _⦋n⦌ ≃ A)
    (s : (singularSet X) _⦋n⦌) :
    coordinates e (simplexGenerator.{u, 0} (singularSet X) s) = FreeAddCommGroup.of (e s) := by
  rw [← (exists_chain_equiv.{u, 0} (singularSet X) n).choose_spec s, coordinates,
    AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  exact FreeAddCommGroup.lift_apply_of (FreeAddCommGroup.of ∘ e) s

theorem simplexGenerator_one_boundary (s : (singularSet X) _⦋1⦌) :
    coordinates (vertexEquiv X) (((chains X).d 1 0) (simplexGenerator.{u, 0} (singularSet X) s)) =
      FreeAddCommGroup.of (edgeEquiv X s 1) - FreeAddCommGroup.of (edgeEquiv X s 0) := by
  erw [simplexGenerator_boundary.{u, 0} (singularSet X) (n := 0) s, Fin.sum_univ_two]
  simp [coordinates_generator, vertexEquiv_face_zero, vertexEquiv_face_one, sub_eq_add_neg]

theorem simplexGenerator_two_boundary (s : (singularSet X) _⦋2⦌) :
    coordinates (edgeEquiv X) (((chains X).d 2 1) (simplexGenerator.{u, 0} (singularSet X) s)) =
      triangleBoundary (triangleEquiv X s) := by
  erw [simplexGenerator_boundary.{u, 0} (singularSet X) (n := 1) s, Fin.sum_univ_three]
  simp [coordinates_generator, edgeEquiv_face, triangleBoundary, sub_eq_add_neg]

end ComplexGeometry.Singular
