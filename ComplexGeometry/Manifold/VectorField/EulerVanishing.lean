module

import ComplexGeometry.Manifold.Topology.LocalIndex.SurfaceEuler
import ComplexGeometry.Manifold.VectorField.PositiveCovector
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.Manifold.VectorField.ChartVelocity
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Manifold.VectorField.ContinuousVelocity

/-!
# Vanishing of the Euler characteristic from a nowhere zero field
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module TauCeti

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X]

theorem eulerChar_eq_zero_of_field (d : finrank ℂ E = 2) {V : X → E}
    (hV : ∀ x, ContinuousAt (chartVelocity V x) x) (hn : ∀ x, V x ≠ 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  have hf : {x | V x = 0}.Finite := finite_empty.subset fun x hx ↦ (hn x hx).elim
  simpa using SurfaceZero.eulerChar_eq_sum d (V := fun x ↦ V x)
    (continuous_tangent_iff_chartVelocity.mpr hV) hf (fun _ ↦ 0) (fun x hx ↦ (hn x hx).elim)

theorem eulerChar_eq_zero_of_locally_exact (d : finrank ℂ E = 2)
    (α : X → E →ₗ[ℂ] ℂ) (hα : ∀ x, α x ≠ 0)
    (hl : ∀ x, ∃ f : X → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x ∧
      ∀ᶠ y in 𝓝 x, modelDifferential E ℂ f y = α y) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 := by
  obtain ⟨V,hV,hp⟩ := exists_positive_covector_lift α hα hl
  refine eulerChar_eq_zero_of_field d hV fun x hx ↦ ?_
  simpa [hx] using hp x

end ComplexGeometry
