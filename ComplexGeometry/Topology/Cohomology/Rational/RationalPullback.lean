module

public import ComplexGeometry.Topology.Cohomology.Rational.RationalComparison
public import ComplexGeometry.Topology.Homotopy.HomotopicMaps
public import ComplexGeometry.Topology.Homology.Singular.SingularMap

/-!
# Rational cohomology as linear functionals, naturally in the space
-/

@[expose] public noncomputable section

open Filter Function Set
open CategoryTheory AlgebraicTopology
open scoped Topology

namespace ComplexGeometry

namespace RationalCohomology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Singular pullback with rational coefficients as a linear map. -/
abbrev pullback (f : C(X, Y)) (n : ℕ) : RationalCohomology Y n →ₗ[ℚ] RationalCohomology X n :=
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
    (TopCat.ofHom f) n).hom

/-- Evaluation on rational homology. -/
abbrev periods (X : Type) [TopologicalSpace X] (n : ℕ) :
    RationalCohomology X n ≃ₗ[ℚ] Module.Dual ℚ (RationalHomology X n) :=
  (TopCat.of X).singularCohomologyDualEquiv (k := ℚ) n

theorem periods_pullback (f : C(X, Y)) {n : ℕ} (α : RationalCohomology Y n) :
    periods X n (pullback f n α) = (periods Y n α).comp (RationalHomology.map f n) := by
  ext z
  simp only [periods, TopCat.singularCohomologyDualEquiv_apply, LinearMap.comp_apply]
  have hh := TopCat.singularKronecker_naturality
    (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) (TopCat.ofHom f) ℚ n α
  exact ConcreteCategory.congr_hom hh z

theorem pullback_comp (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) :
    (pullback f n).comp (pullback g n) = pullback (g.comp f) n := by
  ext α
  apply (periods X n).injective
  ext z
  simp only [LinearMap.comp_apply, periods_pullback, RationalHomology.map_comp_apply]

@[simp] theorem pullback_id (X : Type) [TopologicalSpace X] (n : ℕ) :
    pullback (ContinuousMap.id X) n = LinearMap.id := by
  ext α
  apply (periods X n).injective
  ext z
  simp only [LinearMap.id_apply, periods_pullback, LinearMap.comp_apply, RationalHomology.map_id]

theorem pullback_eq_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) (n : ℕ) :
    pullback f n = pullback g n := by
  ext α
  apply (periods X n).injective
  rw [periods_pullback, periods_pullback, RationalHomology.map_eq_of_homotopic h]

theorem injective_pullback_one {p : C(X, Y)} (hs : Function.Surjective (FirstHomology.map p)) :
    Function.Injective (pullback p 1) := by
  intro α β he
  apply (periods Y 1).injective
  apply RationalHomology.ext_on_integral
  intro z
  obtain ⟨w, rfl⟩ := hs z
  have hh := congrArg (fun c : RationalCohomology X 1 ↦
    periods X 1 c (IntegralHomology.toRational X 1 w)) he
  simp only [periods_pullback, LinearMap.comp_apply, ← IntegralHomology.toRational_map,
    IntegralHomology.map_one] at hh
  exact hh

end RationalCohomology

end ComplexGeometry
