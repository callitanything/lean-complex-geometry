module

public import SeveralComplexVariables.AnalyticGerm
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import ComplexGeometry.Manifold.Chart.ChartFunctions

/-!
# A holomorphic germ selected from a finite family is one of those germs
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

theorem exists_eventuallyEq_of_finite_holomorphic {E M ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [Finite ι] {x : M} {f : M → ℂ} {g : ι → M → ℂ}
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f x)
    (hg : ∀ i, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (g i) x)
    (h : ∀ᶠ y in 𝓝 x, ∃ i, f y = g i y) : ∃ i, f =ᶠ[𝓝 x] g i := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  have he : e x ∈ e.target := e.map_source hx
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hx] using (e.continuousAt_symm he).tendsto
  let d : ι → E → ℂ := fun i ↦ (f - g i) ∘ e.symm
  have hd : ∀ i, AnalyticAt ℂ (d i) (e x) := fun i ↦
    (analyticAt_symm_chart_iff x hx).mpr (hf.sub (hg i))
  let a : ι → SeveralComplexVariables.AnalyticGerm ℂ (e x) :=
    fun i ↦ SeveralComplexVariables.AnalyticGerm.ofAnalyticAt (d i) (hd i)
  have hp : (∏ i, a i) = 0 := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_finsetProd]
    change (∏ i, (Filter.Germ.coeRingHom (𝓝 (e x))) (d i)) = 0
    rw [← map_prod]
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [ht.eventually h] with z hz
    obtain ⟨i, hi⟩ := hz
    rw [Fintype.prod_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [d, Function.comp_apply, Pi.sub_apply, hi, sub_self]
  have hex : ∃ i, a i = 0 := by
    by_contra hn
    push Not at hn
    exact (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hn i)) hp
  obtain ⟨i, hi⟩ := hex
  have hdi : d i =ᶠ[𝓝 (e x)] 0 := by
    apply (SeveralComplexVariables.AnalyticGerm.ofAnalyticAt_eq_iff
      (hf := hd i) (hg := analyticAt_const)).mp
    change SeveralComplexVariables.AnalyticGerm.ofAnalyticAt (d i) (hd i) = 0 at hi
    change SeveralComplexVariables.AnalyticGerm.ofAnalyticAt (d i) (hd i) =
      SeveralComplexVariables.AnalyticGerm.ofAnalyticAt (0 : E → ℂ) analyticAt_const
    rw [SeveralComplexVariables.AnalyticGerm.ofAnalyticAt_zero]
    exact hi
  refine ⟨i, ?_⟩
  have hdi' := (e.continuousAt hx).tendsto.eventually hdi
  filter_upwards [hdi', e.open_source.mem_nhds hx] with y hy hyS
  change (f - g i) (e.symm (e y)) = 0 at hy
  rw [e.left_inv hyS] at hy
  exact sub_eq_zero.mp hy

end ComplexGeometry
