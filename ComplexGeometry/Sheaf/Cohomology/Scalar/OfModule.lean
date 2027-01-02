module

public import ComplexGeometry.Sheaf.Cohomology.Scalar.Finiteness
public import ComplexGeometry.Sheaf.Cohomology.Euler.ModuleEulerChar
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Sheaf.Cohomology.CohomologyBound

/-!
# Forgetting the function action and retaining the constants
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.SheafScalars

open CategoryTheory CategoryTheory.Limits Opposite Module

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  (A : SheafOfModules.{0} (holomorphicStructureSheaf E M))

/-- Constant multipliers on the underlying additive sheaf. -/
def ofModule : SheafScalars (additiveSheaf A) where
  act z := additiveSheafMap (scalarEnd A z)
  add z w := by rw [scalarEnd_add, additiveSheafMap, Functor.map_add]
  mul z w := by rw [scalarEnd_mul, additiveSheafMap, Functor.map_comp]
  one := by rw [scalarEnd_one, additiveSheafMap, (SheafOfModules.toSheaf _).map_id]

/-- The two scalar actions on cohomology agree on the nose. -/
def moduleEquiv (q : ℕ) : (ofModule A).H q ≃ₗ[ℂ] moduleCohomology A q :=
  LinearEquiv.refl _ _

theorem eulerChar_ofModule : (ofModule A).eulerChar = moduleEulerChar A := by
  exact congrArg finsum (funext fun n ↦
    congrArg (fun k : ℕ ↦ (-1 : ℤ) ^ n * k) (moduleEquiv A n).finrank_eq)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [CompactSpace M]

theorem finiteCohomology_ofModule (h : IsCoherent A) : (ofModule A).FiniteCohomology where
  finite q := by
    have := h.finiteDimensional_cohomology q
    exact Module.Finite.equiv (moduleEquiv A q).symm
  bounded := by
    obtain ⟨b,hb⟩ := exists_cohomology_bound E M
    filter_upwards [eventually_ge_atTop b] with q hq
    have := hb A h q hq
    exact (moduleEquiv A q).injective.subsingleton

end ComplexGeometry.SheafScalars
