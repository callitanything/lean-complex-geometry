module

import ComplexGeometry.LineBundle.Section.Tangent.Gluing
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import ComplexGeometry.LineBundle.Basic
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.Manifold.VectorField.ChartVelocity
import ComplexGeometry.Manifold.Chart.ChartFunctions

/-!
# Gluing holomorphic maps from a line bundle to the tangent bundle
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (L : LineCocycle E X ι) {D : Set X}
  [FiniteDimensional ℂ E]

/-- Extend on a dense set and retain a pointwise property of the
preferred coefficients. The resulting local regularity uses the
differential of a fixed chart on the target tangent vectors. -/
theorem exists_tangent_map_of_chart_extensions (hD : Dense D)
    (Z : X → E) (P : X → E → Prop)
    (h : ∀ x, ∃ W : X → E, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ W x ∧ P x (W x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ D →
        W y = L.factor (L.indexAt x) (L.indexAt y) y • chartVelocity Z x y) :
    ∃ V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y, (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      (∀ x, P x (V x)) ∧ (∀ x ∈ D, V x = Z x) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  choose F hF hP he using h
  refine ⟨fun x ↦ F x x,?_,hP,?_⟩
  · intro x
    apply (hF x).congr_of_eventuallyEq
    have ha := (analyticAt_symm_chart_iff x (mem_chart_source E x)).mpr (hF x)
    have ht := ((chartAt E x).continuousAt (mem_chart_source E x)).eventually ha.eventually_analyticAt
    filter_upwards [(L.domain _).isOpen.eventually_mem (L.mem_domain x),
      (chartAt E x).open_source.eventually_mem (mem_chart_source E x),
      ht,(he x).eventually_nhds] with y hyl hys hay hey
    change L.factor (L.indexAt x) (L.indexAt y) y •
      mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (chartAt E x) y (F y y) = F x y
    rw [mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℂ,E)) hys]
    exact L.twisted_chartVelocity_extension_change hD hys hyl (hF y).continuousAt
      ((analyticAt_symm_chart_iff x hys).mp hay).continuousAt (he y) hey
  · intro x hx
    have hv := (he x).self_of_nhds hx
    rwa [L.self _ x (L.mem_domain x),one_smul,chartVelocity_self] at hv

end ComplexGeometry.LineCocycle
