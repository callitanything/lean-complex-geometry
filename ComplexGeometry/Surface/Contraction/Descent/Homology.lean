module

public import ComplexGeometry.Surface.Contraction.Descent.Relative
import ComplexGeometry.Topology.PointReplacement.IntegralCollapse
import ComplexGeometry.Curve.Sphere.SimplyConnected
import ComplexGeometry.Topology.Homology.DegreeOne.HomologyStructure
public import ComplexGeometry.Topology.Betti.Basic
public import ComplexGeometry.Topology.Homology.DegreeOne.IntegralRelative
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The homology map of contraction in degrees one and two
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

open Singular

include D in
theorem simplyConnected_range : SimplyConnectedSpace (range i) := by
  let := RiemannSphere.simplyConnected
  exact D.curve.embedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

variable [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [SecondCountableTopology X]

theorem bijective_relativeIntegralMap (n : ℕ) :
    Bijective (relativeIntegralMap D.projection D.mapsTo_curve n) := by
  have := D.isIso_relativeMap integerCoefficients.{0} n
  exact ConcreteCategory.bijective_of_isIso
    (TopPair.singularHomologyMap D.relativeMap integerCoefficients.{0} n)

theorem ker_map (k : ℕ) :
    LinearMap.ker (IntegralHomology.map D.projection (k+1)) =
      LinearMap.range (IntegralHomology.map (⟨i,D.curve.holomorphic.continuous⟩ :
        C(RiemannSphere,X)) (k+1)) := by
  rw [ker_integralMap_of_collapse _ D.mapsTo_curve k
    (D.bijective_relativeIntegralMap _).injective]
  exact ker_toRelative_range ⟨i,D.curve.holomorphic.continuous⟩ D.curve.embedding _

theorem bijective_map_one : Bijective (IntegralHomology.map D.projection 1) := by
  let := D.simplyConnected_range
  refine ⟨LinearMap.ker_eq_bot.mp ?_,surjective_integralMap_of_collapse _
    D.mapsTo_curve 0 (D.bijective_relativeIntegralMap _).surjective
    (surjective_toRelative_one _)⟩
  let := RiemannSphere.simplyConnected
  let := subsingleton_firstHomology_of_simplyConnected RiemannSphere
  rw [D.ker_map 0,LinearMap.range_eq_bot]
  exact Subsingleton.elim _ _

theorem bijective_firstHomology_map : Bijective (FirstHomology.map D.projection) :=
  D.bijective_map_one

theorem firstBettiNumber_eq :
    firstBettiNumber X = firstBettiNumber D.Space :=
  bettiNumber_eq_of_equiv X (n := 1) (AddEquiv.ofBijective _ D.bijective_firstHomology_map)

theorem surjective_map_two : Surjective (IntegralHomology.map D.projection 2) := by
  let := D.simplyConnected_range
  let := subsingleton_firstHomology_of_simplyConnected (range i)
  exact surjective_integralMap_of_collapse _ D.mapsTo_curve 1
    (D.bijective_relativeIntegralMap _).surjective (surjective_toRelative_succ _ 0)

end Contraction

end ComplexGeometry
