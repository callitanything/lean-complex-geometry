module

public import ComplexGeometry.Topology.Cohomology.Rational.OrdinaryCocycles

/-!
# Rational restriction preserves every simplex value
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Singular

open CategoryTheory ANNS.AlgebraicTopology
open HomologicalComplex MonoidalCategory
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open scoped Simplicial

attribute [local instance 2000] ModuleCat.instLinear

variable {X : Type} [TopologicalSpace X] {n : ℕ} (φ : (rationalCochains X).cycles n)

/-- Restriction of scalars changes the coefficient of the simplex from the
lifted integer one to the rational one. -/
theorem rationalCocycle_apply (s : (singularSet X) _⦋n⦌) :
    (rationalCocycle φ).val s =
      ((rationalCochains X).iCycles n φ).hom
        ((singularSet X).ιChainComplex (R := ModuleCat.of ℚ ℚ) s 1) := by
  refine (cocycleOnSimplices_apply X ℚ n (restrictRationalCocycle φ) s).trans ?_
  let f := algebraMap ℤ ℚ
  let t := ModuleCat.uliftUnitToRestrictScalars f
  let g : ((singularSet X).chainComplex (ModuleCat.of ℚ ℚ)).X n ⟶ ModuleCat.of ℚ ℚ :=
    (rationalCochains X).iCycles n φ
  have hr := (TopCat.of X).iCycles_cyclesMap_restrictScalarsCochainMap f t n φ
  have hi := ConcreteCategory.congr_hom
    ((TopCat.of X).ιChainComplex_restrictScalarsChainMap_f f t s) ⟨1⟩
  have ho : t ⟨1⟩ = (1 : ℚ) :=
    (ModuleCat.uliftUnitToRestrictScalars_apply f ⟨1⟩).trans (map_one f)
  refine (congrArg (fun h : (chains X).X n ⟶ ModuleCat.of ℤ ℚ ↦
    h ((singularSet X).ιChainComplex (R := integerCoefficients.{0}) s ⟨1⟩)) hr).trans ?_
  refine (congrArg (fun y : ((singularSet X).chainComplex (ModuleCat.of ℚ ℚ)).X n ↦
    g y) hi).trans ?_
  exact congrArg (fun x : ℚ ↦ g ((singularSet X).ιChainComplex (R := ModuleCat.of ℚ ℚ) s x)) ho

end ComplexGeometry.Singular
