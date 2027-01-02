module

import ComplexGeometry.Surface.Intersection.Twisted.Hermitian
import ComplexGeometry.Surface.Intersection.Twisted.ChangeModel
import ComplexGeometry.Surface.Intersection.Twisted.ChangePair
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import TauCeti.Geometry.Manifold.Morse.CWModel

/-!
# The Euler bound for a line mapping into a tangent bundle

The pairing is the Euler number of the line and its complementary line.
The excess is a sum of strictly positive local indices, one for each zero
of the bundle map.
-/

public noncomputable section

open Module TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace ComplexGeometry.LineCocycle

open SurfaceIndex

variable {E X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] (L : LineCocycle E X ι)

/-- A holomorphic line mapping to the tangent bundle with finitely many zeros
bounds the Euler characteristic from below. Equality holds precisely when
the map is injective in every fiber. -/
theorem twisted_euler_bound (d : finrank ℂ E = 2)
    (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y)
    (hv : ∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x)
    (hfin : {y | V y = 0}.Finite) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    let t := L.intersectionNumber d (L.homLine ((canonicalLine E X).power (-1 : ℤ)))
    t ≤ eulerChar X ∧ (t = eulerChar X ↔ ∀ x, V x ≠ 0) := by
  let F := EuclideanSpace ℂ (Fin 2)
  have hd : finrank ℂ F = 2 := finrank_euclideanSpace_fin
  let e : E ≃L[ℂ] F := ContinuousLinearEquiv.ofFinrankEq (d.trans hd.symm)
  let := rechart e X
  let := rechart_isManifold (X := X) e
  let φ := (rechartEquiv e X).symm
  have hz (x : X) : transport e V x = 0 ↔ V x = 0 := e.map_eq_zero_iff
  have hZ : {x | transport e V x = 0} = {x | V x = 0} := Set.ext hz
  have h := twisted_euler_hermitian hd (L.pullback φ.contMDiff)
    (transport e V) (transport_field L e V hv) (hZ.symm ▸ hfin)
  dsimp only at h
  rw [pullback_pair L d hd φ] at h
  exact ⟨h.1,h.2.trans (forall_congr' fun x ↦ not_congr (hz x))⟩

end ComplexGeometry.LineCocycle
