module
import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveCover
import ComplexGeometry.Surface.AlgebraicDimension.Zero.TwoCurveCover
import ComplexGeometry.Surface.AlgebraicDimension.One.ClassVIIPunctured
import ComplexGeometry.Surface.AlgebraicDimension.DimensionBounds
import ComplexGeometry.Surface.AlgebraicDimension.PositivePencil
import ComplexGeometry.Surface.Intersection.Pairing.RationalVanishing
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Manifold.PuncturedSpace.PuncturedProjection
public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-! # Punctured covers for class VII surfaces containing a curve -/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module CategoryTheory Opposite Topology
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open LineCocycle
/-- The complex model of a compact complex surface is nontrivial because its dimension is two. -/
theorem IsCompactComplexSurface.nontrivial_model {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace Y] [ChartedSpace V Y]
    (h : IsCompactComplexSurface V Y) : Nontrivial V :=
  nontrivial_of_finrank_pos (R := ℂ) (by rw [h.dimension]; decide)

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] {S : Set X}

/-- Algebraic dimension two is impossible when the second Betti number vanishes. -/
theorem IsCompactComplexSurface.algebraicDimension_ne_two_of_bettiNumber_eq_zero
    (hX : IsCompactComplexSurface E X) (hb : bettiNumber X 2 = 0) :
    algebraicDimension E X ≠ 2 := by
  intro ha
  obtain ⟨A,_,_,_,_,_,hp,_⟩ := exists_positive_pencil hX.dimension ha
  have hzero := A.intersectionNumber_eq_zero_of_rationalFirstChern_eq_zero
    (A.rationalFirstChern_eq_zero_of_bettiNumber_eq_zero hb) hX.dimension A
  rw [hzero] at hp
  exact lt_irrefl 0 hp

omit [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X] [ConnectedSpace X] in
/-- A compact connected Hausdorff class VII surface with $b_2 = 0$ and a nonempty analytic
curve has a holomorphic punctured cover. The model and surface are in `Type` as in the existing
algebraic-dimension and cohomology comparisons. -/
theorem IsClassVII.hasPuncturedCover_of_curve
    (hVII : IsClassVII E X) (hb : bettiNumber X 2 = 0)
    (hS : IsAnalyticHypersurface E S) (hne : S.Nonempty) :
    @HasPuncturedCover E X _ _ hVII.1.nontrivial_model _ _ := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hVII.1.dimension
  let : T2Space X := hVII.1.hausdorff
  let : CompactSpace X := hVII.1.compact
  let : ConnectedSpace X := hVII.1.connected
  let : Nontrivial E := hVII.1.nontrivial_model
  rcases hVII.1.algebraicDimension_cases with ha | ha | ha
  · obtain ⟨x,hx⟩ := hne
    have hx' : x ∈ ⋃ T ∈ analyticComponents E S, T := by
      rw [hS.iUnion_analyticComponents]
      exact hx
    obtain ⟨T,hT,hxT⟩ := mem_iUnion₂.mp hx'
    have hTa : IsAnalyticHypersurface E T := hS.component hT
    have hTi : IsIrreducibleAnalyticSubset E T := hT.1.1
    by_cases hsecond : ∃ V : Set X, IsAnalyticHypersurface E V ∧
        IsIrreducibleAnalyticSubset E V ∧ V ≠ T
    · obtain ⟨V,hV,hVi,hVT⟩ := hsecond
      exact hVII.hasPuncturedCover_of_two_irreducible_curves ha hb hTa hTi hV hVi hVT.symm
    · have hunique : ∀ V : Set X, IsAnalyticHypersurface E V →
          IsIrreducibleAnalyticSubset E V → V = T := by
        intro V hV hVi
        by_contra hVT
        exact hsecond ⟨V,hV,hVi,hVT⟩
      exact hVII.hasPuncturedCover_of_unique_irreducible_curve ha hb hTa hTi hunique
  · exact hVII.hasPuncturedCover_of_algebraicDimension_one hb ha
  · exact (hVII.1.algebraicDimension_ne_two_of_bettiNumber_eq_zero hb ha).elim
end ComplexGeometry
