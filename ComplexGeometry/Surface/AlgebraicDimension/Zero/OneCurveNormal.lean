module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveTorsion
import ComplexGeometry.Surface.AlgebraicDimension.Zero.NormalPeriod
import ComplexGeometry.Surface.AlgebraicDimension.Zero.CurveSmooth
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.Normalization.CompactNormalization
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.Surface.Classification.Table.ClassVIINumerics
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Finite normal order for the unique curve on a class VII surface
-/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
namespace ComplexGeometry

open LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] {S : Set X}

/-- The normal line of the unique curve has finite order on its normalization. -/
theorem IsAnalyticHypersurface.exists_normal_torsion_of_classVII
    (hS : IsAnalyticHypersurface E S) (hi : IsIrreducibleAnalyticSubset E S)
    (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0)
    (hb : bettiNumber X 2 = 0)
    (hunique : ∀ Z : Set X, IsAnalyticHypersurface E Z →
      IsIrreducibleAnalyticSubset E Z → Z = S) :
    ∃ Y : CompactNormalization E S, (hS.reducedLine.pullback Y.holomorphic).IsTorsion := by
  obtain ⟨B,_,_,_,_,_,_,ν,hν,hsm,hg⟩ :=
    hS.exists_smooth_genus_one_normalization_of_classVII hi hVII ha hb
  let Y : CompactNormalization E S := { Source := B, map := ν, isNormalization := hν }
  obtain ⟨T,htinf,hc,ht⟩ := exists_infinite_order_line_trivial_on_genus_one
    Y.holomorphic hVII.irregularity_and_euler.1 hVII.2.2 hg
  have hs : hS.reducedSection ≠ 0 := by
    obtain ⟨x,hx⟩ := hS.isReduced_reducedSection.dense_nonzero.nonempty
    intro hz
    exact hx (congrFun (congrArg Subtype.val hz) x)
  exact ⟨Y,hS.isReduced_reducedSection.normal_isTorsion_of_infinite_order
    hVII.1.dimension hb hVII.irregularity_and_euler.2.2 hs hS hi hsm hunique Y htinf hc ht⟩

end ComplexGeometry
