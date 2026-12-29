module

public import ComplexGeometry.Surface.Fibration.VerticalField.VerticalVector

/-!
# The vertical field in a chart with nonzero relative coefficient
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

theorem exists_verticalVector_unit (hi : p x ∈ R.domain i)
    (hU : U.val x ≠ 0) (hb : p x ∈ (chartAt ℂ b).source) :
    ∃ c : X → ℂ, ContinuousAt c x ∧ c x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ (chartAt E x).source,
        preferredToChart hy (verticalVector hp R U e i y) =
          c y • surfaceVector e (chartDifferential E ℂ (curveParameter b ∘ p) x y) := by
  let L := ((R.homLine (canonicalLine ℂ B)).pullback hp).homLine (canonicalLine E X)
  have hx : x ∈ L.domain ((i,b),x) := ⟨⟨hi,hb⟩,mem_chart_source E x⟩
  have h := (L.mem_sections_iff.mp U.property _ x hx).contMDiffAt
    ((L.domain _).isOpen.mem_nhds hx)
  have hn := mt (L.coeff_eq_zero_iff U.val hx).mp hU
  refine ⟨_,h.continuousAt.inv₀ hn,inv_ne_zero hn,?_⟩
  filter_upwards [(L.domain _).isOpen.mem_nhds hx] with y hy hy'
  exact preferredToChart_verticalVector hp R U e i hy'
    (show p y ∈ (chartAt ℂ b).source from hy.1.2)

end ComplexGeometry
