module

import ComplexGeometry.Surface.MinimalModel.Sequence.PointBlowdownBetti
import ComplexGeometry.Manifold.Topology.ComplexDuality
import ComplexGeometry.Topology.Duality.FourManifold.FourEuler
public import ComplexGeometry.Surface.Blowup.PointBlowupManifold
public import ComplexGeometry.Topology.Betti.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Surface.Blowup.Canonical.Modification
import Mathlib.Tactic.ReduceModChar

/-!
# The Euler characteristic of the blowup in the rank-one case
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup

open Module TauCeti

open scoped TauCeti.ComplexManifold
open Singular

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable (e : E ≃L[ℂ] ℂ × ℂ) (a : M)

theorem eulerChar_eq_four_of_betti (h₁ : firstBettiNumber M = 0) (h₂ : bettiNumber M 2 = 1) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (PointBlowup e a)
    eulerChar (PointBlowup e a) = 4 := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (PointBlowup e a)
  change eulerChar (PointBlowup e a) = 4
  obtain ⟨h,h'⟩ := PointBlowup.bettiNumbers e a
  rw [eulerChar_eq_bettiNumbers_four
    (complexFundamentalOrientation (PointBlowup e a) (r := 1) (finrank_eq_two e))
    (real_dimension_of_complex (r := 1) (finrank_eq_two e)),h,h',h₁,h₂]
  norm_num

end ComplexGeometry.PointBlowup
