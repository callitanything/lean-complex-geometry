module

public import ComplexGeometry.Fibration.Parallel.RegularRationalSections
public import ComplexGeometry.Sheaf.Period.Rational.RationalSectionModule
import ComplexGeometry.Topology.FiberBundle.Parallel.ParallelEvaluation
import ComplexGeometry.Fibration.LocalProduct.RegularProducts

/-!
# The vector space of sections over regular values
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E D : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  {U V : Opens B}

variable [SecondCountableTopology X] (hpr : IsProperMap p) (hs : Surjective p)
  [SecondCountableTopology U]
  (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))

/-- A linear isomorphism with the parallel families on a regular open set. -/
def rationalValuesEquiv :
    rationalFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U ≃ₗ[ℚ]
      parallelFiberClasses (⟨p, hp.continuous⟩ : C(X, B)) U 1 :=
  LinearEquiv.ofBijective (rationalValues hp U).toRatLinearMap
    (bijective_rationalValues hp hpr hs hd)

include hpr hs hd

theorem finrank_rationalFirstSections [PathConnectedSpace U] (a : U) :
    Module.finrank ℚ (rationalFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U) =
      Module.finrank ℚ (invariantFiberClasses (⟨p, hp.continuous⟩ : C(X, B)) a 1) := by
  calc
    _ = Module.finrank ℚ (parallelFiberClasses (⟨p, hp.continuous⟩ : C(X, B)) U 1) :=
      (rationalValuesEquiv hp hpr hs hd).finrank_eq
    _ = _ := (hasLocalProducts_tube hp hpr hs hd).finrank_parallelFiberClasses
      (fun b ↦ hpr.isCompact_preimage isCompact_singleton) a 1

theorem range_evaluate_rationalValues [PathConnectedSpace U] (a : U) :
    LinearMap.range ((evaluateFiber (⟨p, hp.continuous⟩ : C(X, B)) a 1).comp
      (rationalValues hp U).toRatLinearMap) =
      invariantFiberClasses (⟨p, hp.continuous⟩ : C(X, B)) a 1 := by
  rw [LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (bijective_rationalValues hp hpr hs hd).surjective)]
  exact (hasLocalProducts_tube hp hpr hs hd).range_evaluateFiber
    (fun b ↦ hpr.isCompact_preimage isCompact_singleton) a 1

end ComplexGeometry
