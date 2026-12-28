module

public import ComplexGeometry.Topology.Homology.Singular.SingularMap
public import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Finite generation of first homology in a right exact sequence
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {F X B : Type} [TopologicalSpace F] [TopologicalSpace X] [TopologicalSpace B]

theorem moduleFinite_firstHomology_of_exact
    {i : C(F, X)} {p : C(X, B)}
    [Module.Finite ℤ (FirstHomology F)] [Module.Finite ℤ (FirstHomology B)]
    (he : Exact (FirstHomology.map i) (FirstHomology.map p))
    (hs : Surjective (FirstHomology.map p)) :
    Module.Finite ℤ (FirstHomology X) := by
  let I : FirstHomology F →ₗ[ℤ] FirstHomology X := {
    toFun := FirstHomology.map i
    map_add' := (FirstHomology.map i).map_add
    map_smul' := by
      intro c x
      change (FirstHomology.map i) ((inferInstance : Module ℤ (FirstHomology F)).smul c x) =
        (inferInstance : Module ℤ (FirstHomology X)).smul c ((FirstHomology.map i) x)
      rw [int_smul_eq_zsmul, int_smul_eq_zsmul]
      exact (FirstHomology.map i).map_zsmul c x }
  let P : FirstHomology X →ₗ[ℤ] FirstHomology B := {
    toFun := FirstHomology.map p
    map_add' := (FirstHomology.map p).map_add
    map_smul' := by
      intro c x
      change (FirstHomology.map p) ((inferInstance : Module ℤ (FirstHomology X)).smul c x) =
        (inferInstance : Module ℤ (FirstHomology B)).smul c ((FirstHomology.map p) x)
      rw [int_smul_eq_zsmul, int_smul_eq_zsmul]
      exact (FirstHomology.map p).map_zsmul c x }
  exact Module.Finite.of_exact (f := I) (g := P) he hs

end ComplexGeometry
