module

public import ComplexGeometry.Manifold.Topology.LocalIndex.EulerSum
public import ComplexGeometry.Manifold.Topology.LocalIndex.Transport
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ComplexGeometry.Manifold.Topology.LocalIndex.SurfaceZero
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import ComplexGeometry.Manifold.Topology.ComplexEulerNumber
public import ComplexGeometry.Manifold.Topology.LocalIndex.ChangeModel
public import ComplexGeometry.Manifold.Topology.LocalIndex.Section
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# The sum formula for an arbitrary norm on the model
-/

public noncomputable section

open Bundle CategoryTheory Filter Function Module Set TauCeti Topology
open scoped ContDiff Manifold TauCeti.ComplexManifold ENat
namespace ComplexGeometry

open Singular SurfaceIndex

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X] [CompactSpace X] (d : finrank ℂ E = 2)

variable {V : ∀ y : X, TangentSpace 𝓘(ℂ, E) y}

include d in
/-- On a compact complex surface a continuous tangent field with the
specified germs computes the topological Euler characteristic. -/
theorem SurfaceZero.eulerChar_eq_sum
    (hV : Continuous fun y ↦ TotalSpace.mk' E y (V y)) (hfin : {x | V x = 0}.Finite)
    (m : X → ℕ) (hm : ∀ x, V x = 0 → SurfaceZero V x (m x)) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) X
    eulerChar X = ∑ x ∈ hfin.toFinset, (m x : ℤ) := by
  let F := EuclideanSpace ℂ (Fin 2)
  have hd : finrank ℂ F = 2 := finrank_euclideanSpace_fin
  obtain ⟨l⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (d.trans hd.symm)
  let L : E ≃L[ℂ] F := l.toContinuousLinearEquiv
  let := rechart L X
  let := rechart_isManifold (X := X) L
  have hz (x : X) : transport L V x = 0 ↔ V x = 0 := L.map_eq_zero_iff
  have hs : {x | transport L V x = 0} = {x | V x = 0} := Set.ext hz
  have hf : {x | transport L V x = 0}.Finite := hs.symm ▸ hfin
  have he := eulerChar_eq_sum_surfaceZero hd (continuous_transport L hV) hf m
    (fun x hx ↦ transport_zero L (hm x ((hz x).mp hx)))
  have heq : hf.toFinset = hfin.toFinset := by ext x; simp [hz]
  rw [heq] at he
  exact he

end ComplexGeometry
