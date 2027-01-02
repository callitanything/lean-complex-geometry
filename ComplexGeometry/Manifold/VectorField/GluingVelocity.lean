module

public import ComplexGeometry.Manifold.VectorField.ChartVelocity
import ComplexGeometry.Manifold.Chart.ChartFunctions

/-!
# Gluing fixed-chart continuations of a velocity field
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]

/-- Assemble the values of local extensions in the preferred frames.
A pointwise predicate can be carried through the construction. -/
theorem exists_vectorField_of_chart_extensions {S D : Set X} (hS : IsOpen S) (hD : Dense D)
    (V : X → E) (P : X → E → Prop)
    (h : ∀ x ∈ S, ∃ W : X → E, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ W x ∧ P x (W x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ D → W y = chartVelocity V x y) :
    ∃ Z : X → E, ∀ x ∈ S, IsHolomorphicVectorFieldAt Z x ∧ P x (Z x) ∧
      (x ∈ D → Z x = V x) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  choose! F hF hP he using h
  refine ⟨fun x ↦ F x x,fun x hx ↦ ⟨?_,hP x hx,?_⟩⟩
  · apply (hF x hx).congr_of_eventuallyEq
    have hs := (chartAt E x).open_source.eventually_mem (mem_chart_source E x)
    have ha := (analyticAt_symm_chart_iff x (mem_chart_source E x)).mpr (hF x hx)
    have ht := ((chartAt E x).continuousAt (mem_chart_source E x)).eventually ha.eventually_analyticAt
    filter_upwards [hS.eventually_mem hx,hs,ht,(he x hx).eventually_nhds] with y hy hys hay hey
    exact chartVelocity_extension_change hD hys (hF y hy).continuousAt
      ((analyticAt_symm_chart_iff x hys).mp hay).continuousAt (he y hy) hey
  · intro hxd
    exact ((he x hx).self_of_nhds hxd).trans (chartVelocity_self V x)

omit [FiniteDimensional ℂ E] in
theorem IsHolomorphicVectorFieldAt.eq_of_dense {V W : X → E} {D : Set X} (hD : Dense D)
    {x : X} (hv : IsHolomorphicVectorFieldAt V x) (hw : IsHolomorphicVectorFieldAt W x)
    (he : ∀ᶠ y in 𝓝 x, y ∈ D → V y = W y) : V x = W x := by
  rw [← chartVelocity_self V x,← chartVelocity_self W x]
  apply tendsto_nhds_unique_of_frequently_eq (f := chartVelocity V x) (g := chartVelocity W x)
    (ContMDiffAt.continuousAt hv).tendsto (ContMDiffAt.continuousAt hw).tendsto
  apply ((mem_closure_iff_frequently.mp (hD x)).and_eventually he).mono
  rintro y ⟨hy,hey⟩
  rw [chartVelocity,chartVelocity,hey hy]

end ComplexGeometry
