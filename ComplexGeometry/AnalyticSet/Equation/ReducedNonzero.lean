module

public import ComplexGeometry.AnalyticSet.Equation.ReducedPair
import ComplexGeometry.Manifold.Chart.ChartFunctions
import SeveralComplexVariables.AnalyticGerm.Fiber

/-!
# Nonzero germs in a reduced presentation

Every squarefree analytic germ is nonzero. This detects local
nonvanishing of each input from the factorization itself.
-/

public section

open Filter Set IsManifold SeveralComplexVariables SeveralComplexVariables.AnalyticGerm
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [Fintype J]
  {x : M} {f g : M → ℂ} {s : J → M → ℂ} {m a : J → ℕ}

private theorem reducedEquationsAt_frequently_ne_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {z : F}
    {p q : F → ℂ} {t : J → F → ℂ} {b d : J → ℕ}
    (h : ReducedEquationsAt p q t b d z) :
    (∃ᶠ y in 𝓝 z, p y ≠ 0) ∧ ∃ᶠ y in 𝓝 z, q y ≠ 0 := by
  classical
  have hp (n : J → ℕ) :
      (∏ i, (ofAnalyticAt (t i) (h.equations i)) ^ n i) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact pow_ne_zero _ (h.factors.reduced i).ne_zero
  have hp' : ofAnalyticAt p h.first ≠ 0 := by
    intro hz
    exact hp b (h.factors.first.eq_zero_iff.mpr hz)
  have hq' : ofAnalyticAt q h.second ≠ 0 := by
    intro hz
    exact hp d (h.factors.second.eq_zero_iff.mpr hz)
  constructor
  · exact Filter.not_eventually.mp ((ofAnalyticAt_ne_zero_iff h.first).mp hp')
  · exact Filter.not_eventually.mp ((ofAnalyticAt_ne_zero_iff h.second).mp hq')

theorem HasReducedPairAt.frequently_ne_zero (h : HasReducedPairAt E f g s m a x) :
    ∃ᶠ y in 𝓝 x, f y ≠ 0 := by
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hx] using (e.continuousAt_symm (e.map_source hx)).tendsto
  exact ht.frequently (reducedEquationsAt_frequently_ne_zero h).1

theorem HasReducedPairAt.frequently_ne_zero_second (h : HasReducedPairAt E f g s m a x) :
    ∃ᶠ y in 𝓝 x, g y ≠ 0 := by
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hx] using (e.continuousAt_symm (e.map_source hx)).tendsto
  exact ht.frequently (reducedEquationsAt_frequently_ne_zero h).2

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]

theorem HasReducedPairAt.regular_first (h : HasReducedPairAt E f g s m a x) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f x := by
  exact (analyticAt_symm_chart_iff x (mem_chart_source E x)).mp h.first

theorem HasReducedPairAt.regular_second (h : HasReducedPairAt E f g s m a x) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ g x := by
  exact (analyticAt_symm_chart_iff x (mem_chart_source E x)).mp h.second

end ComplexGeometry
