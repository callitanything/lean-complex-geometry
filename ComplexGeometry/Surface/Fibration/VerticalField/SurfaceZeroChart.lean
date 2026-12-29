module

public import ComplexGeometry.Manifold.Topology.LocalIndex.SurfaceZero
public import ComplexGeometry.Manifold.Chart.ChartFunctions
public import ComplexGeometry.Manifold.Derivative.LocalInverse

/-!
# A criterion for the local index using coordinates on the surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable [FiniteDimensional ℂ E] {x : M} {z w : M → ℂ}
variable {V : ∀ y : M, TangentSpace 𝓘(ℂ,E) y} {m : ℕ}

theorem SurfaceZero.of_coordinate_pair
    (hq : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ (fun y ↦ (z y,w y)) x)
    (hz : z x = 0) (hw : w x = 0) {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0) (hg₀ : g 0 = 0) (hm : analyticOrderAt g 0 = (m : ℕ∞))
    {A : M → ℂ × ℂ →L[ℂ] E} (hA : ContinuousAt A x) (hi : Bijective (A x))
    (hv : (fun y ↦ modelDifferential E E (chartAt E x) y (V y)) =ᶠ[𝓝 x]
      fun y ↦ A y (g (z y), w y)) : SurfaceZero V x m := by
  let φ := chartAt E x
  have hx : x ∈ φ.source := mem_chart_source E x
  have he : φ.symm (φ x) = x := φ.left_inv hx
  let q (y : M) := (z y,w y)
  have hj : Bijective (fderiv ℂ (q ∘ φ.symm) (φ x)) := by
    have h : Bijective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) q x) :=
      (hq.mfderivToContinuousLinearEquiv (by simp)).bijective
    rw [(show ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ q x from
      hq.contMDiffAt).mdifferentiableAt (by simp) |>.mfderiv_abuse] at h
    simp only [modelWithCornersSelf_coe,range_id,fderivWithin_univ] at h
    exact h
  refine ⟨A ∘ φ.symm,q ∘ φ.symm,g,?_,?_,
    (analyticAt_symm_chart_iff x hx).mpr hq.contMDiffAt,?_,hj,hg,hg₀,hm,?_⟩
  · exact (show ContinuousAt A (φ.symm (φ x)) by rw [he]; exact hA).comp
      (φ.continuousAt_symm (φ.map_source hx))
  · change Bijective (A (φ.symm (φ x)))
    rwa [he]
  · rw [comp_apply,he]
    exact Prod.ext hz hw
  · filter_upwards [hv,φ.open_source.mem_nhds hx] with y hy hy'
    change _ = A (φ.symm (φ y)) (g (z (φ.symm (φ y))),w (φ.symm (φ y)))
    rw [φ.left_inv hy']
    exact hy

end ComplexGeometry
