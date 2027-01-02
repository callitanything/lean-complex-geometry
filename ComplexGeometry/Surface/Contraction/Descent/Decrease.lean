module

import ComplexGeometry.Surface.Contraction.Descent.Betti
import ComplexGeometry.Topology.Betti.BettiDuality
public import TauCeti.Geometry.Manifold.Complex.FiniteCWType
public import ComplexGeometry.Surface.Contraction.CurveContraction
public import ComplexGeometry.Topology.Betti.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Surface.Contraction.Descent.Homology
import ComplexGeometry.Surface.Contraction.Manifold

/-!
# An integer measure for termination on compact surfaces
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

variable [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X]

theorem compact_bettiNumber_two :
    bettiNumber X 2 = bettiNumber D.Space 2 + 1 := by
  let := e.symm.toLinearEquiv.finiteDimensional
  let := ChartedSpace.secondCountable_of_sigmaCompact E X
  exact D.bettiNumber_two

theorem compact_firstBettiNumber :
    firstBettiNumber X = firstBettiNumber D.Space := by
  let := e.symm.toLinearEquiv.finiteDimensional
  let := ChartedSpace.secondCountable_of_sigmaCompact E X
  exact D.firstBettiNumber_eq

theorem toNat_bettiNumber_two :
    (bettiNumber X 2).toNat = (bettiNumber D.Space 2).toNat + 1 := by
  let := TauCeti.ComplexManifold.finiteCWType D.Space 𝓘(ℂ,E) (n := ∞) (by simp)
  rw [D.compact_bettiNumber_two,ENat.toNat_add (bettiNumber_ne_top_of_finiteCW _ _)
    (by simp),ENat.toNat_one]

theorem decreases : (bettiNumber D.Space 2).toNat < (bettiNumber X 2).toNat :=
  D.toNat_bettiNumber_two.symm ▸ Nat.lt_succ_self _

end Contraction

end ComplexGeometry
