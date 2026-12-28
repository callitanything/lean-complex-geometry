module

public import ComplexGeometry.Manifold.Germ.GermCoordinates
public import ComplexGeometry.Manifold.Germ.AnalyticChart

/-!
# Persistence of nonzero and relatively prime germs
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open SeveralComplexVariables

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] {x a : M} {f g : M → ℂ}

namespace holomorphicGerms

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem ofFun_eq_zero_iff (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x) :
    ofFun hf = 0 ↔ f =ᶠ[𝓝 x] 0 :=
  ofFun_eq_iff hf (contMDiffAt_const (c := (0 : ℂ)))

/-- The germ stays nonzero near the point even if its value vanishes. -/
theorem eventually_ne_zero_ofFun (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hn : ofFun hf ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∃ hy : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f y, ofFun hy ≠ 0 := by
  have hx := mem_chart_source E x
  have h := AnalyticGerm.eventually_ne_zero_ofAnalyticAt
    ((analyticAt_symm_chart_iff x hx).mpr hf)
    (show inChart hx (ofFun hf) ≠ 0 from
      (map_ne_zero_iff _ (bijective_inChart hx).injective).mpr hn)
  filter_upwards [((chartAt E x).continuousAt hx).tendsto.eventually h,
    (chartAt E x).open_source.mem_nhds hx] with y hy hys
  obtain ⟨hy, hn⟩ := hy
  refine ⟨(analyticAt_symm_chart_iff x hys).mp hy, fun hz ↦ hn ?_⟩
  exact (congrArg (inChart hys) hz).trans (map_zero _)

theorem isRelPrime_inChart_iff (ha : x ∈ (chartAt E a).source)
    (u v : holomorphicGerms E x) :
    IsRelPrime (inChart ha u) (inChart ha v) ↔ IsRelPrime u v := by
  let e := chartEquiv ha
  change IsRelPrime (e u) (e v) ↔ _
  refine ⟨IsRelPrime.of_map e, fun h ↦ IsRelPrime.of_map e.symm ?_⟩
  simpa only [AlgEquiv.symm_apply_apply] using h

theorem eventually_isRelPrime_ofFun
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x)
    (hp : IsRelPrime (ofFun hf) (ofFun hg)) :
    ∀ᶠ y in 𝓝 x, ∃ (hfy : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f y)
      (hgy : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g y), IsRelPrime (ofFun hfy) (ofFun hgy) := by
  have hx := mem_chart_source E x
  have h := AnalyticGerm.eventually_isRelPrime_ofAnalyticAt
    ((analyticAt_symm_chart_iff x hx).mpr hf) ((analyticAt_symm_chart_iff x hx).mpr hg)
    ((isRelPrime_inChart_iff hx _ _).mpr hp)
  filter_upwards [((chartAt E x).continuousAt hx).tendsto.eventually h,
    (chartAt E x).open_source.mem_nhds hx] with y hy hys
  obtain ⟨hfy, hgy, hy⟩ := hy
  exact ⟨(analyticAt_symm_chart_iff x hys).mp hfy,
    (analyticAt_symm_chart_iff x hys).mp hgy, (isRelPrime_inChart_iff hys _ _).mp hy⟩

end holomorphicGerms

end ComplexGeometry
