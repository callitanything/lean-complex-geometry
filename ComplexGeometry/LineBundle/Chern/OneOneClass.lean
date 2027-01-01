module

public import ComplexGeometry.Topology.Cohomology.CechDeRham.HolomorphicImage
public import ComplexGeometry.LineBundle.Chern.Lifting
public import ComplexGeometry.Manifold.Hermitian.HodgeDecomposition

/-!
# Integral classes of type `(1, 1)`

An integral class of degree two on a complex manifold is the first Chern class of a holomorphic line
bundle if its complex values are the periods of a closed form without a component of type `(0, 2)`.
In particular this holds if its de Rham class contains a closed form of type `(1, 1)`. This is the
Lefschetz theorem on `(1, 1)`-classes, and the argument uses no metric.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry
open ANNS.AlgebraicTopology ComplexGeometry.Singular
open scoped Manifold ContDiff TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  [ParacompactSpace M] [SigmaCompactSpace M]

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

variable (E) in
/-- The complex de Rham class with the same values on integral homology as an integral class. -/
def integralDeRhamClass {k : ℕ} (a : SingularCohomology M ℤ k) : ComplexDeRham E M k :=
  (complexDeRhamPeriodEquiv E M k).symm
    ((Int.castAddHom ℂ).comp (evalSingular M ℤ k a).toAddMonoidHom)

omit [ParacompactSpace M] in
/-- The periods of the de Rham class of an integral class. -/
theorem period_integralDeRhamClass {k : ℕ} (a : SingularCohomology M ℤ k)
    (u : IntegralHomology M k) : complexDeRhamPeriodEquiv E M k (integralDeRhamClass E a) u =
      (evalSingular M ℤ k a u : ℂ) :=
  DFunLike.congr_fun ((complexDeRhamPeriodEquiv E M k).apply_symm_apply _) u

omit [ParacompactSpace M] in
theorem integralDeRhamClass_add {k : ℕ} (a b : SingularCohomology M ℤ k) :
    integralDeRhamClass E (a + b) = integralDeRhamClass E a + integralDeRhamClass E b := by
  refine (complexDeRhamPeriodEquiv E M k).injective (AddMonoidHom.ext fun u ↦ ?_)
  rw [LinearEquiv.map_add, AddMonoidHom.add_apply, period_integralDeRhamClass,
    period_integralDeRhamClass, period_integralDeRhamClass, LinearMap.map_add, LinearMap.add_apply,
    Int.cast_add]

/-- **Integral classes without a part of type `(0, 2)`.** An integral class of degree two whose de
Rham class is represented by a closed form with zero component of type `(0, 2)` is the first Chern
class of a holomorphic line bundle. The manifold need not be compact. -/
theorem exists_firstChern_of_typeProjection_eq_zero (a : SingularCohomology M ℤ 2)
    (φ : complexClosedForms E M 2) (hφ : (J₀).typeProjection 0 2 φ.val = 0)
    (h : deRhamClass E M 2 φ = integralDeRhamClass E a) :
    ∃ L : LineCocycle E M M, L.firstChern = a :=
  LineCocycle.exists_firstChern_of_singularToHolomorphic_eq_zero E M a
    (singularToHolomorphic_eq_zero a φ hφ fun u ↦
      (congrArg (fun c ↦ complexDeRhamPeriodEquiv E M 2 c u) h).trans
        (period_integralDeRhamClass a u))

/-- **The Lefschetz theorem on `(1, 1)`-classes.** An integral class of degree two whose de Rham
class belongs to `H^{1,1}`, that is, contains a closed form of type `(1, 1)`, is the first Chern
class of a holomorphic line bundle. -/
theorem lefschetz_one_one (a : SingularCohomology M ℤ 2)
    (h : integralDeRhamClass E a ∈ hodgePiece E M 2 1 1) :
    ∃ L : LineCocycle E M M, L.firstChern = a := by
  obtain ⟨φ, ht, hφ⟩ := (mem_hodgePiece (by norm_num)).mp h
  exact exists_firstChern_of_typeProjection_eq_zero a φ (ht.typeProjection_of_ne (by simp)) hφ

end ComplexGeometry
