module

import ComplexGeometry.Surface.Contraction.Descent.Splitting
import ComplexGeometry.Algebra.AbelianGroup.RankProductInteger
public import ComplexGeometry.Surface.Contraction.CurveContraction
public import ComplexGeometry.Topology.Betti.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Compactness.Paracompact

/-!
# Change of the second Betti number under contraction
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

open PointBlowup

open CategoryTheory Limits AlgebraicTopology

universe u v w

namespace Contraction

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {i : RiemannSphere → X}
  {e : E ≃L[ℂ] ℂ × ℂ} (D : Contraction e i)

open Module

variable [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  [ParacompactSpace X] [SecondCountableTopology X]

attribute [local instance high] Prod.instModule

theorem bettiNumber_two : bettiNumber X 2 = bettiNumber D.Space 2 + 1 := by
  rw [bettiNumber_eq_of_equiv X D.homologyEquiv.toAddEquiv,rank_prod_of_domain,
    rank_self,map_add,map_one]
  rfl

end Contraction

end ComplexGeometry
