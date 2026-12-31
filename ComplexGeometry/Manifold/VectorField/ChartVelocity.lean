module

public import ComplexGeometry.Manifold.Chart.ChartFunctions
public import ComplexGeometry.Manifold.Chart.ChartDifferential

/-!
# Velocity in a fixed chart and comparison on dense sets
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

/-- Velocity in chart `a`, starting with tangent vectors stored in
the preferred chart at each point. -/
def chartVelocity (V : X → E) (a y : X) : E :=
  tangentCoordChange 𝓘(ℂ,E) y a y (V y)

@[simp] theorem chartVelocity_self (V : X → E) (a : X) :
    chartVelocity V a a = V a :=
  tangentCoordChange_self (by simp)

theorem chartVelocity_change (V : X → E) {x a y : X}
    (hx : y ∈ (chartAt E x).source) (ha : y ∈ (chartAt E a).source) :
    tangentCoordChange 𝓘(ℂ,E) x a y (chartVelocity V x y) = chartVelocity V a y :=
  tangentCoordChange_comp (by simp only [extChartAt_source]
                              exact ⟨⟨mem_chart_source E y,hx⟩,ha⟩)

/-- Holomorphicity in the preferred tangent trivialization near `x`. -/
def IsHolomorphicVectorFieldAt (V : X → E) (x : X) : Prop :=
  ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartVelocity V x) x

variable {V : X → E} {D : Set X} {a x : X} {F G : X → E}

/-- If two continuous functions agree with the chart descriptions of
a field on a dense set, they transform correctly even at the center. -/
theorem chartVelocity_extension_change (hD : Dense D) (ha : x ∈ (chartAt E a).source)
    (hf : ContinuousAt F x) (hg : ContinuousAt G x)
    (hF : ∀ᶠ y in 𝓝 x, y ∈ D → F y = chartVelocity V x y)
    (hG : ∀ᶠ y in 𝓝 x, y ∈ D → G y = chartVelocity V a y) :
    tangentCoordChange 𝓘(ℂ,E) x a x (F x) = G x := by
  have he : x ∈ (extChartAt 𝓘(ℂ,E) x).source ∩ (extChartAt 𝓘(ℂ,E) a).source := by
    simpa only [extChartAt_source] using
      (show x ∈ (chartAt E x).source ∩ (chartAt E a).source from ⟨mem_chart_source _ _,ha⟩)
  have ht := ((continuousOn_tangentCoordChange (I := 𝓘(ℂ,E)) x a) _ he).continuousAt
    (by rw [extChartAt_source,extChartAt_source]
        exact ((chartAt E x).open_source.inter (chartAt E a).open_source).mem_nhds
          ⟨mem_chart_source E x,ha⟩)
  apply tendsto_nhds_unique_of_frequently_eq (ht.clm_apply hf).tendsto hg.tendsto
  have hs := ((chartAt E x).open_source.inter (chartAt E a).open_source).eventually_mem
    (show x ∈ _ from ⟨mem_chart_source E x,ha⟩)
  apply ((mem_closure_iff_frequently.mp (hD x)).and_eventually
    (hF.and (hG.and hs))).mono
  rintro y ⟨hy,h₁,h₂,hx',ha'⟩
  rw [h₁ hy,h₂ hy,chartVelocity_change V hx' ha']

end ComplexGeometry
