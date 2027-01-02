module

public import ComplexGeometry.Curve.Chart.CurveParameter
import ComplexGeometry.Manifold.Submersion.SubmersionSection
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# An arc transverse to a fiber at a regular point
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B M E F : Type*}
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {b : B} {U : Opens B} {x : M}

theorem exists_curveParameter_inverse (b : B) :
    ∃ c : ℂ → B, c 0 = b ∧ ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ c 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), curveParameter b (c z) = z := by
  let a := chartAt ℂ b
  let c : ℂ → B := fun z ↦ a.symm (z + a b)
  have htarget : a b ∈ a.target := a.map_source (mem_chart_source ℂ b)
  have hc0 : c 0 = b := by
    simp [c, a, (chartAt ℂ b).left_inv (mem_chart_source ℂ b)]
  have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ c 0 := by
    have hs : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ a.symm (a b) :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas b) htarget
    have hshift : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z : ℂ ↦ z + a b) 0 :=
      (contDiff_id.add contDiff_const).contMDiff.contMDiffAt
    have hs' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ a.symm ((fun z : ℂ ↦ z + a b) 0) := by
      simpa using hs
    exact hs'.comp 0 hshift
  refine ⟨c, hc0, hc, ?_⟩
  have hh : ∀ᶠ z : ℂ in 𝓝 0, z + a b ∈ a.target :=
    (continuousAt_id.add continuousAt_const).eventually (by
      simpa using a.open_target.mem_nhds htarget)
  filter_upwards [hh] with z hz
  change a (a.symm (z + a b)) - a b = z
  rw [a.right_inv hz]
  simp

include e in
theorem exists_transverse_parameter_arc (hb : b ∈ U) (hx : p x = b)
    (hd : Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) :
    ∃ c : ℂ → fiberTube hp.continuous U,
      (c 0).val = x ∧ ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), curveParameter b (p (c z).val) = z := by
  classical
  obtain ⟨c, hc0, hc, hcparam⟩ := exists_curveParameter_inverse b
  obtain ⟨V, σ, hxV, hσ, hsm, hright⟩ := exists_local_section_of_surjective_mfderiv e hp hd
  have hbV : b ∈ V := hx ▸ hxV
  have hσb : σ b = x := hx ▸ hσ
  have hxU : p x ∈ U := hx ▸ hb
  let a : ℂ → fiberTube hp.continuous U := fun z ↦
    if hz : p (σ (c z)) ∈ U then ⟨σ (c z), hz⟩ else ⟨x, hxU⟩
  have hcV : ∀ᶠ z in 𝓝 (0 : ℂ), c z ∈ V := by
    apply hc.continuousAt.eventually
    rw [hc0]
    exact V.isOpen.mem_nhds hbV
  have hcU : ∀ᶠ z in 𝓝 (0 : ℂ), c z ∈ U := by
    apply hc.continuousAt.eventually
    rw [hc0]
    exact U.isOpen.mem_nhds hb
  have ha : ∀ᶠ z in 𝓝 (0 : ℂ), (a z).val = σ (c z) := by
    filter_upwards [hcV, hcU] with z hzV hzU
    have hh := hright (c z) hzV
    simp [a, hh, hzU]
  refine ⟨a, ?_, ?_, ?_⟩
  · simp [a, hc0, hσb, hxU]
  · apply (ContMDiffAt.subtypeVal_comp_iff (fiberTube hp.continuous U) a 0).mp
    have hs := (hsm b hbV).contMDiffAt (V.isOpen.mem_nhds hbV)
    have hs' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ σ (c 0) := by rw [hc0]; exact hs
    have hcomp := hs'.comp 0 hc
    exact hcomp.congr_of_eventuallyEq ha
  · filter_upwards [ha, hcV, hcparam] with z hz hzV hpar
    rw [hz, hright (c z) hzV]
    exact hpar

end ComplexGeometry
