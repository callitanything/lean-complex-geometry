module

public import ComplexGeometry.Manifold.OneForm.Cohomology.ClosedOneForm
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The Poincaré lemma in degree one on a real manifold

The model-space result supplies a differentiable primitive. The
derivative equals the given smooth coefficient function on an open
ball, hence the primitive is smooth there.
-/

@[expose] public noncomputable section

open Function Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

namespace RealOneForm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M} {α η : RealOneForm E M}
  {u v : M → ℝ}

open Metric

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem coeff_chart_comp (α : RealOneForm E M) (i : M)
    (hx : x ∈ (chartAt E i).source) :
    (α.coeff (chartAt E i).symm (chartAt E i x)).comp
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E i) x) = α x := by
  let e := chartAt E i
  have hd := (mdifferentiable_chart (I := 𝓘(ℝ,E)) i).symm_comp_deriv hx
  change (α (e.symm (e x))).comp ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e x)).comp
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e x)) = _
  have hh : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e x)).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e x) =
      (tangentSpaceCast 𝓘(ℝ,E) x (e.symm (e x))).toContinuousLinearMap := hd
  rw [hh,e.left_inv hx]
  rfl

theorem Closed.locallyExact (h : α.Closed) : α.LocallyExact := by
  intro i
  let e := chartAt E i
  let β := α.coeff e.symm
  have hm : i ∈ e.source := mem_chart_source E i
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hm))
  let U := ball (e i) r
  have ho : IsOpen U := isOpen_ball
  have hs : ContDiffOn ℝ ∞ β U := (h i).1.mono hsub
  obtain ⟨g,hg⟩ := (convex_ball (e i) r).exists_forall_hasFDerivAt_of_fderiv_symmetric ho
    (hs.differentiableOn (by simp)) (fun z hz ↦ (h i).2 z (hsub hz))
  have hd : ContDiffOn ℝ ∞ g U := by
    refine (contDiffOn_infty_iff_fderiv_of_isOpen ho).mpr
      ⟨fun _ hz ↦ (hg _ hz).differentiableAt.differentiableWithinAt,?_⟩
    exact hs.congr (fun z hz ↦ (hg z hz).fderiv)
  refine ⟨g ∘ e,?_⟩
  filter_upwards [e.open_source.eventually_mem hm,
    (e.continuousAt hm).preimage_mem_nhds (ball_mem_nhds (e i) hr)] with x hx hx'
  have hg' : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ g (e x) :=
    contMDiffAt_iff_contDiffAt.mpr (hd.contDiffAt (ho.mem_nhds hx'))
  have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e x :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas i) hx
  refine ⟨hg'.comp x he,?_⟩
  rw [mvfderiv_comp x (hg'.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp)),
    mvfderiv_eq_fderiv,(hg _ hx').fderiv]
  exact α.coeff_chart_comp i hx

theorem closed_iff_locallyExact : α.Closed ↔ α.LocallyExact :=
  ⟨Closed.locallyExact,LocallyExact.closed⟩

end RealOneForm

end ComplexGeometry
