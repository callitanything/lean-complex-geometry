module

import ComplexGeometry.Manifold.Topology.LocalIndex.Section
import ComplexGeometry.Manifold.Topology.ComplexEulerNumber
public import ComplexGeometry.Manifold.Topology.LocalIndex.SurfaceZero
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel

/-!
# The Euler characteristic as a sum of transverse orders
-/

public noncomputable section

open Bundle CategoryTheory Filter Function Module Set TauCeti Topology
open scoped ContDiff Manifold TauCeti.ComplexManifold ENat
namespace ComplexGeometry

open Singular

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X] [CompactSpace X] (d : finrank ℂ E = 2)

variable {V : ∀ y : X, TangentSpace 𝓘(ℂ, E) y}

include d in
/-- A finite zero set contributes the sum of the one-variable orders.
The vector field may be merely continuous away from the prescribed germs. -/
theorem eulerChar_eq_sum_surfaceZero
    (hV : Continuous fun y ↦ TotalSpace.mk' E y (V y)) (hfin : {x | V x = 0}.Finite)
    (m : X → ℕ) (hm : ∀ x, V x = 0 → SurfaceZero V x (m x)) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) X
    eulerChar X = ∑ x ∈ hfin.toFinset, (m x : ℤ) := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) X
  let := VectorBundle.restrictScalars ℝ ℂ E (TangentSpace 𝓘(ℂ, E) : X → Type)
  have hd : finrank ℂ E = 1 + 1 := d
  rw [← eval_tangentEuler_eq_eulerChar hd, complexEulerClass_def,
    VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex _ _
      (complexFundamentalOrientation X hd) hV _ hfin]
  refine Finset.sum_congr rfl ?_
  intro x hx
  have hz : V x = 0 := hfin.mem_toFinset.mp hx
  exact SurfaceZero.sectionIndex hd hV hz (hm x hz)

end ComplexGeometry
