module

public import ComplexGeometry.Surface.Intersection.Equation.ChartWedge
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# A triangular expression for two Jacobian determinants
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {k : Basis (Fin 2) ℂ E} {x : M} {m : ℕ} {f : M → ℂ}

/-- In local coordinates centered at the point the two minors of the differential
against the coordinate differentials generate the pair consisting of a
one-variable germ of order `m` and the second coordinate. The triangular
change of generators is continuous and invertible at the center. -/
def HasWedgeForm (k : Basis (Fin 2) ℂ E) (f : M → ℂ) (x : M) (m : ℕ) : Prop :=
  ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x ∧
  ∃ (z w : M → ℂ) (g : ℂ → ℂ) (A B C : M → ℂ),
    IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ (fun y ↦ (z y,w y)) x ∧
    z x = 0 ∧ w x = 0 ∧ AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ analyticOrderAt g 0 = (m : ℕ∞) ∧
    ContinuousAt A x ∧ ContinuousAt B x ∧ ContinuousAt C x ∧ B x ≠ 0 ∧ C x ≠ 0 ∧
    ∀ᶠ y in 𝓝 x, chartWedge k f w x y = B y * g (z y) + A y * w y ∧
      chartWedge k f z x y = C y * w y

theorem HasWedgeForm.congr (h : HasWedgeForm k f x m) {f' : M → ℂ}
    (he : f' =ᶠ[𝓝 x] f) : HasWedgeForm k f' x m := by
  obtain ⟨hf,z,w,g,A,B,C,hq,hz,hw,hg,hg₀,hm,hA,hB,hC,hB₀,hC₀,hj⟩ := h
  refine ⟨hf.congr_of_eventuallyEq he,z,w,g,A,B,C,hq,hz,hw,hg,hg₀,hm,hA,hB,hC,hB₀,hC₀,?_⟩
  filter_upwards [hj,eventually_eventually_nhds.mpr he,
    (chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy hy' hys
  have hd : modelDifferential E ℂ f' y = modelDifferential E ℂ f y :=
    LinearMap.ext fun v ↦ DFunLike.congr_fun
      (Filter.EventuallyEq.mfderiv_eq hy' (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ))) v
  rw [chartWedge_eq k _ w hys,chartWedge_eq k _ z hys,hd,← chartWedge_eq k f w hys,
    ← chartWedge_eq k f z hys]
  exact hy

end ComplexGeometry
