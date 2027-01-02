module

public import ComplexGeometry.Manifold.VectorField.ChartVelocity
public import ComplexGeometry.Algebra.AlternatingForm.SurfaceVector
public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Morphism.Basic
public import ComplexGeometry.Manifold.Chart.ChartDifferential
import ComplexGeometry.Algebra.AlternatingForm.SurfaceVectorChange
import ComplexGeometry.Surface.Fibration.VerticalField.SurfaceParameterChange

/-!
# Local expression of the relative differential in the tangent bundle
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

/-- The determinant in the source cancels the change of tangent
coordinates. The only scalar left is the transition on the base. -/
theorem relativeDifferential_chart {x y : X} (hy : y ∈ (chartAt E x).source)
    (hb : p y ∈ (chartAt ℂ (p x)).source) :
    let A := (canonicalLine E X).homLine ((canonicalLine ℂ B).pullback hp)
    A.factor (A.indexAt x) (A.indexAt y) y •
      chartVelocity (fun z ↦ surfaceVector e (modelDifferential E ℂ p z)) x y =
      surfaceVector e (chartDifferential E ℂ (curveParameter (p x) ∘ p) x y) := by
  change (transition E x y y ^ (-1 : ℤ) * transition ℂ (p x) (p y) (p y)) •
    preferredToChart hy (surfaceVector e (modelDifferential E ℂ p y)) = _
  rw [surfaceVector_change, det_preferredToChart, chartDifferential_curveParameter_comp hp hy hb,
    map_smul, smul_smul, zpow_neg, zpow_one, mul_comm _ (transition ℂ _ _ _),
    mul_assoc, inv_mul_cancel₀ (transition_ne_zero hy (mem_chart_source E y)), mul_one]

include hp in
theorem relativeDifferential_self (x : X) :
    surfaceVector e (chartDifferential E ℂ (curveParameter (p x) ∘ p) x x) =
      surfaceVector e (modelDifferential E ℂ p x) := by
  let A := (canonicalLine E X).homLine ((canonicalLine ℂ B).pullback hp)
  have he := relativeDifferential_chart hp e (mem_chart_source E x) (mem_chart_source ℂ (p x))
  dsimp only at he
  rw [A.self _ x (A.mem_domain x), one_smul, chartVelocity_self] at he
  exact he.symm

end ComplexGeometry
