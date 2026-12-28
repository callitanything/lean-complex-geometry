module

public import ComplexGeometry.Analysis.Hypersurface.Graph.GraphBranches

/-!
# Vanishing on a finite union of analytic graphs
-/

public section

open Function Filter Set SeveralComplexVariables SeveralComplexVariables.AnalyticGerm
open scoped Topology

namespace ComplexGeometry

namespace GraphBranches

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x : E} {z : ℂ} {Z : Set (E × ℂ)} [Finite ι] (G : GraphBranches x z Z ι)

theorem restrict_eq_zero_iff {u : E × ℂ → ℂ} (hu : AnalyticAt ℂ u (x, z)) :
    G.restrict (ofAnalyticAt u hu) = 0 ↔ ∀ᶠ p in 𝓝 (x, z), p ∈ Z → u p = 0 := by
  constructor
  · intro h
    have heach (i : ι) : ∀ᶠ y in 𝓝 x, u (y, G.branch i y) = 0 := by
      have hi := congrFun h i
      rw [G.restrict_apply] at hi
      have hzero : ofAnalyticAt (fun y ↦ u (y, G.branch i y))
          (hu.comp_of_eq (analyticAt_id.prod (G.analytic i)) (Prod.ext rfl (G.value i))) =
          ofAnalyticAt (0 : E → ℂ) analyticAt_const := by simpa only [ofAnalyticAt_zero, Pi.zero_apply] using hi
      exact ofAnalyticAt_eq_iff.mp hzero
    have hall : ∀ᶠ y in 𝓝 x, ∀ i, u (y, G.branch i y) = 0 := eventually_all.mpr heach
    filter_upwards [G.support, (continuous_fst.tendsto (x, z)).eventually hall] with p hp hzero hpZ
    obtain ⟨i, hi⟩ := hp.mp hpZ
    have he : (p.1, G.branch i p.1) = p := by
      cases p
      simp_all
    simpa only [he] using hzero i
  · intro h
    funext i
    have ht : Tendsto (fun y ↦ (y, G.branch i y)) (𝓝 x) (𝓝 (x, z)) := by
      simpa only [G.value i, id_eq] using (analyticAt_id.prod (G.analytic i)).continuousAt.tendsto
    have hz : ∀ᶠ y in 𝓝 x, u (y, G.branch i y) = 0 := by
      filter_upwards [ht.eventually h, ht.eventually G.support] with y hy hs
      apply hy
      exact hs.mpr ⟨i, rfl⟩
    rw [G.restrict_apply]
    change ofAnalyticAt (fun y ↦ u (y, G.branch i y)) _ = 0
    rw [← ofAnalyticAt_zero (𝕜 := ℂ) (E := E) (x := x)]
    exact ofAnalyticAt_eq_iff.mpr hz

end GraphBranches

end ComplexGeometry
