module

public import ComplexGeometry.Topology.Cohomology.Integral.IntegralCohomology
public import ComplexGeometry.Topology.Homology.DegreeOne.HomologyStructure
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Integral cohomology when a Betti number vanishes

Only finite generation of the preceding integral homology is needed
to compute the finite torsion group. The vanishing criterion does not
require finite generation in the cohomological degree.
-/

public section

open CategoryTheory

namespace ComplexGeometry.Singular

open ANNS.AlgebraicTopology

variable (X : Type) [TopologicalSpace X] (n : ℕ)

/-- With finitely generated homology, a zero Betti number detects a finite group. -/
theorem finite_integralHomology_of_bettiNumber_eq_zero [Module.Finite ℤ (IntegralHomology X n)]
    (hb : bettiNumber X n = 0) : Finite (IntegralHomology X n) := by
  exact Module.finite_of_fg_torsion _ ((bettiNumber_eq_zero_iff X n).mp hb)

variable [Module.Finite ℤ (IntegralHomology X n)]

/-- If the next Betti number vanishes, the whole cohomology group is torsion.
The identification with the torsion of the preceding homology group need not be natural. -/
theorem integralCohomology_equiv_torsion (hb : bettiNumber X (n + 1) = 0) :
    Nonempty (IntegralCohomology X (n + 1) ≃+
      Submodule.torsion ℤ (IntegralHomology X n)) := by
  let : Subsingleton (SingularCohomology X ℚ (n + 1)) :=
    (bettiNumber_eq_zero_iff_rationalCohomology (X := X) (n + 1)).mp hb
  have ht (x : SingularCohomology X ℤ (n + 1)) :
      x ∈ Submodule.torsion ℤ (SingularCohomology X ℤ (n + 1)) := by
    apply (eval_kernel_torsion X (n + 1) (fun i hi ↦ by
      have : i = n := by omega
      subst i
      infer_instance))
    apply LinearMap.mem_ker.mpr
    apply (rationalize_eq_zero_iff x).mp
    exact Subsingleton.elim _ _
  let e := LinearEquiv.ofBijective
    (Submodule.torsion ℤ (SingularCohomology X ℤ (n + 1))).subtype
    ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, ht x⟩, rfl⟩⟩
  obtain ⟨g⟩ := cohomology_torsion X n
  exact ⟨(integralCohomologyEquiv X (n + 1)).toAddEquiv.trans
    (e.symm.toAddEquiv.trans g.toAddEquiv)⟩

theorem finite_integralCohomology_of_bettiNumber_eq_zero (hb : bettiNumber X (n + 1) = 0) :
    Finite (IntegralCohomology X (n + 1)) := by
  let T := Submodule.torsion ℤ (IntegralHomology X n)
  let : Module ℤ T := T.module
  have ht : Module.IsTorsion ℤ T := by
    intro x
    obtain ⟨a, ha⟩ := x.property
    refine ⟨a, ?_⟩
    apply Subtype.ext
    exact ha
  let : Module.Finite ℤ T := (Module.Finite.iff_fg (N := T)).mpr (IsNoetherian.noetherian T)
  let : Finite T := Module.finite_of_fg_torsion T ht
  obtain ⟨e⟩ := integralCohomology_equiv_torsion X n hb
  exact Finite.of_equiv _ e.symm.toEquiv

theorem card_integralCohomology_of_bettiNumber_eq_zero (hb : bettiNumber X (n + 1) = 0) :
    Nat.card (IntegralCohomology X (n + 1)) =
      Nat.card (Submodule.torsion ℤ (IntegralHomology X n)) := by
  obtain ⟨e⟩ := integralCohomology_equiv_torsion X n hb
  exact Nat.card_congr e.toEquiv

omit [Module.Finite ℤ (IntegralHomology X n)] in
theorem subsingleton_integralCohomology_of_bettiNumber_eq_zero
    [Subsingleton (IntegralHomology X n)] (hb : bettiNumber X (n + 1) = 0) :
    Subsingleton (IntegralCohomology X (n + 1)) := by
  let : Finite (IntegralHomology X n) := Finite.of_subsingleton
  let : Module.Finite ℤ (IntegralHomology X n) := Module.Finite.of_finite
  obtain ⟨e⟩ := integralCohomology_equiv_torsion X n hb
  exact e.injective.subsingleton

end ComplexGeometry.Singular
