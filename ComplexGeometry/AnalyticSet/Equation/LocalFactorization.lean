module

public import ComplexGeometry.AnalyticSet.Equation.ReducedPair
public import ComplexGeometry.Analysis.Hypersurface.Reduced.MarkedEquation
import ComplexGeometry.Analysis.Hypersurface.Reduced.ChangeOfEquations
import ComplexGeometry.Manifold.Chart.ChartFunctions
import ComplexGeometry.Algebra.Polynomial.MarkedFactors

/-!
# Factorization of two local holomorphic functions on a manifold

The first equation need only define a nonzero germ. A single finite
family works on a neighborhood, and each weight occurs at smooth
points arbitrarily close to the center.
-/

public section

open Filter Set IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {x : M} {f g : M → ℂ}

theorem exists_local_reduced_pair
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f x) (hg : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ g x)
    (hn : ¬ f =ᶠ[𝓝 x] 0) (hs : ∀ᶠ y in 𝓝 x, g y = 0 → f y = 0) :
    ∃ (n : ℕ) (s : Fin n → M → ℂ) (m a : Fin n → ℕ),
      (∀ᶠ y in 𝓝 x, HasReducedPairAt E f g s m a y) ∧
      ∀ i : Fin n, ∃ᶠ y in 𝓝 x,
        (∀ w, w ≠ (m i, a i) → markedEquation s m a w y ≠ 0) ∧
        ∃ c : ℂ → M, c 0 = y ∧ ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0 ∧
          analyticOrderAt (markedEquation s m a (m i, a i) ∘ c) 0 = 1 := by
  classical
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  have htarget : e x ∈ e.target := e.map_source hx
  have hchart : Tendsto e (𝓝 x) (𝓝 (e x)) := (e.continuousAt hx).tendsto
  have hinv : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hx] using (e.continuousAt_symm htarget).tendsto
  let F : E → ℂ := f ∘ e.symm
  let G : E → ℂ := g ∘ e.symm
  have hF : AnalyticAt ℂ F (e x) := (analyticAt_symm_chart_iff x hx).mpr hf
  have hG : AnalyticAt ℂ G (e x) := (analyticAt_symm_chart_iff x hx).mpr hg
  have hN : ¬ F =ᶠ[𝓝 (e x)] 0 := by
    intro he
    apply hn
    filter_upwards [hchart.eventually he, e.open_source.mem_nhds hx] with y hy hys
    change f (e.symm (e y)) = 0 at hy
    change f y = 0
    simpa only [e.left_inv hys] using hy
  have hS : ∀ᶠ z in 𝓝 (e x), G z = 0 → F z = 0 := hinv.eventually hs
  obtain ⟨n, p, m, a, hp, hprime, hnear⟩ := exists_reducedEquationsAt hF hG hN hS
  let s : Fin n → M → ℂ := fun i ↦ p i ∘ e
  refine ⟨n, s, m, a, ?_, ?_⟩
  · filter_upwards [hchart.eventually hnear, e.open_source.mem_nhds hx] with y hy hys
    have hyt : e y ∈ e.target := e.map_source hys
    have hsame (i : Fin n) : p i =ᶠ[𝓝 (e y)] (s i ∘ e.symm) := by
      filter_upwards [e.open_target.mem_nhds hyt] with z hz
      change p i z = p i (e (e.symm z))
      rw [e.right_inv hz]
    exact HasReducedPairAt.of_chart hys (hy.congr Filter.EventuallyEq.rfl
      Filter.EventuallyEq.rfl hsame)
  · intro i
    have hfreq := frequently_simple_markedEquation hp.equations hprime hp.factors.separate m a i
    have hfreq' := hfreq.and_eventually (e.open_target.mem_nhds htarget)
    apply hinv.frequently
    apply hfreq'.mono
    intro y hy
    obtain ⟨⟨hother, v, hv⟩, hyt⟩ := hy
    have hright : e (e.symm y) = y := e.right_inv hyt
    refine ⟨?_, ?_⟩
    · intro w hw
      have hw' := hother w hw
      simpa [markedEquation, markedProduct, s, Function.comp_def, hright] using hw'
    · let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
      let line : ℂ → E := fun z ↦ y + z • v
      let c : ℂ → M := e.symm ∘ line
      have hline : AnalyticAt ℂ line 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have hline0 : line 0 = y := by simp [line]
      have hinvsmooth : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e.symm y :=
        contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hyt
      have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0 := by
        have hh : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e.symm (line 0) := by
          simpa only [hline0] using hinvsmooth
        exact hh.comp 0 hline.contDiffAt.contMDiffAt
      refine ⟨c, ?_, hc, ?_⟩
      · simp [c, line]
      · have hbase : ∀ᶠ z in 𝓝 (line 0), z ∈ e.target := by
          rw [hline0]
          exact e.open_target.mem_nhds hyt
        have hneartarget : ∀ᶠ z in 𝓝 0, line z ∈ e.target :=
          hline.continuousAt.tendsto.eventually hbase
        have heq : (markedEquation s m a (m i, a i) ∘ c) =ᶠ[𝓝 0]
            (fun z : ℂ ↦ markedEquation p m a (m i, a i) (y + z • v)) := by
          filter_upwards [hneartarget] with z hz
          simp [markedEquation, markedProduct, s, c, line, Function.comp_def, e.right_inv hz]
        rw [analyticOrderAt_congr heq]
        exact hv

end ComplexGeometry
