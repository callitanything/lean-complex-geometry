module

import ComplexGeometry.Topology.Plane.SlitCover
import ComplexGeometry.Topology.Homotopy.SimplyConnectedUnion
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Simple connectivity of punctured vector space
-/

public section

open Module

namespace ComplexGeometry

theorem simplyConnectedSpace_punctured_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (h : 3 ≤ finrank ℝ E) :
    SimplyConnectedSpace {x : E // x ≠ 0} := by
  obtain ⟨_, _, hu, hv, hs, ht, hi, he⟩ := exists_open_pair_punctured E h
  exact simplyConnectedSpace_of_open_pair hu hv hs ht hi he

theorem simplyConnectedSpace_punctured {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (h : 2 ≤ finrank ℂ E) :
    SimplyConnectedSpace {x : E // x ≠ 0} := by
  have := FiniteDimensional.trans ℝ ℂ E
  apply simplyConnectedSpace_punctured_real
  rw [← finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex]
  omega

end ComplexGeometry
