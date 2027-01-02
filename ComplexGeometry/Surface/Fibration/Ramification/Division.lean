module

import ComplexGeometry.Surface.Fibration.Ramification.Chart
public import ComplexGeometry.Algebra.AlternatingForm.SurfaceVector
public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Morphism.Basic
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.Manifold.VectorField.ChartVelocity
import ComplexGeometry.Manifold.VectorField.GluingVelocity

/-!
# Change of frames after removing a divisor from the differential
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {ι : Type*} {R : LineCocycle E X ι} (s : R.sections)

/-- Change from the preferred coefficients on the nonvanishing locus
of a section to a fixed chart after division by that section. -/
theorem relativeDifferential_division {x y : X} (hy : y ∈ (chartAt E x).source)
    (hb : p y ∈ (chartAt ℂ (p x)).source) (hr : y ∈ R.domain (R.indexAt x))
    (hn : s.val y ≠ 0) {w : E}
    (hw : R.coeff s.val (R.indexAt x) y • w = surfaceVector e (chartDifferential E ℂ (curveParameter (p x) ∘ p) x y)) :
    let A := (canonicalLine E X).homLine ((canonicalLine ℂ B).pullback hp)
    let L := A.tensor R
    w = L.factor (L.indexAt x) (L.indexAt y) y •
      chartVelocity (fun z ↦ (s.val z)⁻¹ • surfaceVector e (modelDifferential E ℂ p z)) x y := by
  let A := (canonicalLine E X).homLine ((canonicalLine ℂ B).pullback hp)
  have he := relativeDifferential_chart hp e hy hb
  have hz : R.coeff s.val (R.indexAt x) y ≠ 0 := mt (R.coeff_eq_zero_iff _ hr).mp hn
  change w = (A.factor (A.indexAt x) (A.indexAt y) y * R.factor (R.indexAt x) (R.indexAt y) y) •
    tangentCoordChange 𝓘(ℂ,E) y x y ((s.val y)⁻¹ • surfaceVector e (modelDifferential E ℂ p y))
  dsimp only at he
  rw [← inv_smul_smul₀ hz w, hw, ← he, chartVelocity, map_smul,
    coeff, mul_inv, R.factor_inv (R.mem_domain y) hr, smul_smul, smul_smul]
  congr 1
  ring

end ComplexGeometry
