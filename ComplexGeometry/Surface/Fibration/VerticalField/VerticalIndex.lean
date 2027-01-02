module

import ComplexGeometry.Surface.Fibration.VerticalField.WedgeIndex
import ComplexGeometry.Surface.Fibration.VerticalField.LocalCoefficient
public import ComplexGeometry.Manifold.Topology.LocalIndex.SurfaceZero
public import ComplexGeometry.Surface.Fibration.VerticalField.VerticalVector
public import ComplexGeometry.Surface.Intersection.Equation.WedgeForm
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# Local index data for a continuous multiple of a vertical field
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [FiniteDimensional ℂ E] {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (e : E ≃ₗ[ℂ] ℂ × ℂ) {x : X} {i : κ} {b : B}
variable {l : Basis (Fin 2) ℂ E} {m : ℕ}

theorem HasWedgeForm.surfaceZero_verticalVector
    (h : HasWedgeForm l (curveParameter b ∘ p) x m)
    (hi : p x ∈ R.domain i)
    (hU : U.val x ≠ 0) (hb : p x ∈ (chartAt ℂ b).source)
    {V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y} {d : X → ℂ}
    (hd : ContinuousAt d x) (hd₀ : d x ≠ 0)
    (hV : ∀ᶠ y in 𝓝 x, (V y : E) = d y • verticalVector hp R U e i y) :
    SurfaceZero V x m := by
  obtain ⟨c,hc,hc₀,he⟩ := exists_verticalVector_unit hp R U e hi hU hb
  refine h.surfaceZero e (hd.mul hc) (mul_ne_zero hd₀ hc₀) ?_
  filter_upwards [he,hV,(chartAt E x).open_source.mem_nhds (mem_chart_source E x)]
    with y hy hy' hys
  have hf : modelDifferential E E (chartAt E x) y (V y) =
      preferredToChart hys (V y) := by
    change mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (chartAt E x) y (V y) = _
    rw [mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℂ,E)) hys]
    rfl
  rw [hf,hy',map_smul,hy hys,smul_smul]
  rfl

end ComplexGeometry
