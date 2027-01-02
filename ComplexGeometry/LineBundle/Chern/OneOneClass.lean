module

import ComplexGeometry.Topology.Cohomology.CechDeRham.HolomorphicImage
import ComplexGeometry.LineBundle.Chern.Lifting
public import ComplexGeometry.LineBundle.Chern.Comparison
public import ComplexGeometry.Topology.Cohomology.Linear.AbelianGroups
public import ComplexGeometry.Manifold.Hermitian.Hodge
public import ComplexGeometry.Manifold.OneForm.Cohomology.ComplexPeriods

/-!
# Integral classes of type `(1, 1)`

An integral class of degree two on a complex manifold is the first Chern class of a holomorphic line
bundle if its complex values are the periods of a closed form without a component of type `(0, 2)`.
In particular this holds if its de Rham class contains a closed form of type `(1, 1)`. This is the
Lefschetz theorem on `(1, 1)`-classes, and the argument uses no metric. The model and manifold
lie in `Type`, matching the Hodge-piece and singular first-Chern-class constructions.
-/

public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry
open ANNS.AlgebraicTopology ComplexGeometry.Singular
open scoped Manifold ContDiff TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

/-- A sigma-compact Hausdorff manifold with a finite-dimensional complex model is paracompact. -/
theorem paracompactSpace_of_sigmaCompact_complexManifold (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [ChartedSpace E M] :
    ParacompactSpace M := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  infer_instance

variable (E) in
/-- The complex de Rham class with the same values on integral homology as an integral class. -/
@[expose] def integralDeRhamClass {k : ℕ} (a : IntegralCohomology M k) : ComplexDeRham E M k :=
  (complexDeRhamPeriodEquiv E M k).symm
    ((Int.castAddHom ℂ).comp (evalSingular M ℤ k (integralCohomologyEquiv M k a)).toAddMonoidHom)

private theorem period_integralDeRhamClass_quotient {k : ℕ} (a : IntegralCohomology M k)
    (u : IntegralHomology M k) : complexDeRhamPeriodEquiv E M k (integralDeRhamClass E a) u =
      (evalSingular M ℤ k (integralCohomologyEquiv M k a) u : ℂ) :=
  DFunLike.congr_fun ((complexDeRhamPeriodEquiv E M k).apply_symm_apply _) u

/-- The periods of the de Rham realization are the Kronecker evaluations of the integral class. -/
theorem period_integralDeRhamClass {k : ℕ} (a : IntegralCohomology M k)
    (u : IntegralHomology M k) : complexDeRhamPeriodEquiv E M k (integralDeRhamClass E a) u =
      ((((TopCat.of M).singularKronecker ℤ k (integralEvaluationEquiv M k a)).hom u).down : ℂ) := by
  rw [period_integralDeRhamClass_quotient, eval_integralCohomologyEquiv,
    singularKronecker_integralEvaluationEquiv]

/-- The de Rham realization of integral classes preserves addition in every degree. -/
theorem integralDeRhamClass_add {k : ℕ} (a b : IntegralCohomology M k) :
    integralDeRhamClass E (a + b) = integralDeRhamClass E a + integralDeRhamClass E b := by
  refine (complexDeRhamPeriodEquiv E M k).injective (AddMonoidHom.ext fun u ↦ ?_)
  rw [LinearEquiv.map_add, AddMonoidHom.add_apply, period_integralDeRhamClass_quotient,
    period_integralDeRhamClass_quotient, period_integralDeRhamClass_quotient, map_add, LinearMap.map_add, LinearMap.add_apply,
    Int.cast_add]

/-- **Integral classes without a part of type `(0, 2)`.** An integral class of degree two whose de
Rham class is represented by a closed form with zero component of type `(0, 2)` is the first Chern
class of a holomorphic line bundle. The manifold is Hausdorff and sigma-compact. The proof derives
paracompactness from these properties and the finite-dimensional manifold structure. -/
theorem exists_firstChern_of_typeProjection_eq_zero (a : IntegralCohomology M 2)
    (φ : complexClosedForms E M 2) (hφ : (J₀).typeProjection 0 2 φ.val = 0)
    (h : deRhamClass E M 2 φ = integralDeRhamClass E a) :
    ∃ L : LineCocycle E M M,
      @LineCocycle.firstChernLift E M M _ _ _ _ _
        (paracompactSpace_of_sigmaCompact_complexManifold E) L = a := by
  let : ParacompactSpace M := paracompactSpace_of_sigmaCompact_complexManifold E
  obtain ⟨L, hL⟩ := LineCocycle.exists_firstChern_of_singularToHolomorphic_eq_zero E M
    (integralCohomologyEquiv M 2 a)
    (singularToHolomorphic_eq_zero (integralCohomologyEquiv M 2 a) φ hφ fun u ↦
      (congrArg (fun c ↦ complexDeRhamPeriodEquiv E M 2 c u) h).trans
        (period_integralDeRhamClass_quotient a u))
  refine ⟨L, ?_⟩
  apply (integralCohomologyEquiv M 2).injective
  rw [L.integralCohomologyEquiv_firstChernLift, hL]

/-- **The Lefschetz theorem on `(1, 1)`-classes.** An integral class of degree two whose de Rham
class belongs to `H^{1,1}`, that is, contains a closed form of type `(1, 1)`, is the first Chern
class of a holomorphic line bundle. The manifold is Hausdorff and sigma-compact. The proof derives
paracompactness from these properties and the finite-dimensional manifold structure. -/
theorem lefschetz_one_one (a : IntegralCohomology M 2)
    (h : integralDeRhamClass E a ∈ hodgePiece E M 2 1 1) :
    ∃ L : LineCocycle E M M,
      @LineCocycle.firstChernLift E M M _ _ _ _ _
        (paracompactSpace_of_sigmaCompact_complexManifold E) L = a := by
  obtain ⟨φ, ht, hφ⟩ := (mem_hodgePiece (by norm_num)).mp h
  exact exists_firstChern_of_typeProjection_eq_zero a φ (ht.typeProjection_of_ne (by simp)) hφ

end ComplexGeometry
