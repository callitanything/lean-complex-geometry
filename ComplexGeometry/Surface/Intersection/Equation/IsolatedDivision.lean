module

public import ComplexGeometry.Manifold.Germ.HolomorphicGerms
import ComplexGeometry.Manifold.Extension.DiscreteHartogs
import ComplexGeometry.Manifold.Germ.AnalyticChart
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Cancellation modulo a local equation at an isolated intersection
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M} {f g : M → ℂ}
  [IsManifold 𝓘(ℂ,E) ∞ M] [T1Space M]

namespace holomorphicGerms

open Module

/-- Hartogs extension gives a division test without factoring either equation. -/
theorem dvd_of_dvd_mul_of_isolated (d : 2 ≤ finrank ℂ E)
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x) (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x)
    (hi : ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0 → y = x)
    {z : holomorphicGerms E x} (h : ofFun hf ∣ ofFun hg * z) : ofFun hf ∣ z := by
  classical
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨a,ha,rfl⟩ := exists_rep z
  obtain ⟨v,hv⟩ := h
  obtain ⟨b,hb,rfl⟩ := exists_rep v
  have he : ∀ᶠ y in 𝓝 x, g y * a y = f y * b y :=
    (ofFun_eq_iff (hg.mul ha) (hf.mul hb)).mp hv
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp
    ((eventually_contMDiffAt_scalar hf).and ((eventually_contMDiffAt_scalar hg).and
      ((eventually_contMDiffAt_scalar ha).and ((eventually_contMDiffAt_scalar hb).and
        (hi.and he)))))
  let r (y : M) := if f y = 0 then b y / g y else a y / f y
  have hr : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ r (U \ {x}) := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    obtain ⟨hf',hg',ha',hb',hi',_⟩ := hU hy.1
    by_cases hfy : f y = 0
    · have hg0 : g y ≠ 0 := fun hz ↦ hy.2 (hi' hfy hz)
      apply (hb'.div₀ hg' hg0).congr_of_eventuallyEq
      filter_upwards [ho.mem_nhds hy.1,hg'.continuousAt.eventually_ne hg0] with w hw hgw
      dsimp [r]
      split
      · rfl
      · rename_i hfw
        rw [div_eq_div_iff hfw hgw,mul_comm,mul_comm (b w)]
        exact (hU hw).2.2.2.2.2
    · apply (ha'.div₀ hf' hfy).congr_of_eventuallyEq
      filter_upwards [hf'.continuousAt.eventually_ne hfy] with w hw
      exact ite_eq_right hw
  have hd := HasCodimTwoCharts.singleton d x
  obtain ⟨q,hq,heq,-⟩ := hd.exists_extension isClosed_singleton ho hr
  have hq' := hq.contMDiffAt (ho.mem_nhds hx)
  refine ⟨ofFun hq', (ofFun_eq_iff ha (hf.mul hq')).mpr ?_⟩
  have ha' : ContinuousOn a U := fun y hy ↦ (hU hy).2.2.1.continuousAt.continuousWithinAt
  have hf' : ContinuousOn f U := fun y hy ↦ (hU hy).1.continuousAt.continuousWithinAt
  have he' : EqOn a (f * q) (U \ {x}) := by
    intro y hy
    rw [Pi.mul_apply,heq hy]
    obtain ⟨-, -, -, -, hy',he''⟩ := hU hy.1
    by_cases hfy : f y = 0
    · rw [hfy,zero_mul] at he'' ⊢
      exact (mul_eq_zero.mp he'').resolve_left (fun hz ↦ hy.2 (hy' hfy hz))
    · rw [show r y = a y / f y from ite_eq_right hfy,mul_div_cancel₀ _ hfy]
  have hull : U ⊆ closure (U \ {x}) := by
    simpa [Set.sdiff_eq] using hd.dense_compl.open_subset_closure_inter ho
  exact (he'.of_subset_closure ha' (hf'.mul hq.continuousOn) sdiff_subset hull).eventuallyEq_of_mem
    (ho.mem_nhds hx)

end holomorphicGerms

end ComplexGeometry
