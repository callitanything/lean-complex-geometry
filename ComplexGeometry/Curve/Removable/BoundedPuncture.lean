module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Removing a bounded isolated singularity on a complex curve
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology Classical

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B]

theorem exists_mdifferentiableAt_update_of_bounded {f : B → ℂ} {b : B} {C : ℝ}
    (h : ∀ᶠ a in 𝓝[≠] b, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f a ∧ ‖f a‖ ≤ C) :
    ∃ z : ℂ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (update f b z) b := by
  have h' : ∀ᶠ a in 𝓝 b, a ≠ b →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f a ∧ ‖f a‖ ≤ C :=
    eventually_nhdsWithin_iff.mp h
  obtain ⟨S, hS, hSo, hbS⟩ := mem_nhds_iff.mp h'
  let e := chartAt ℂ b
  let z₀ := e b
  let W : Set ℂ := e.target ∩ e.symm ⁻¹' S
  have hz₀ : z₀ ∈ W := by
    refine ⟨e.map_source (mem_chart_source ℂ b), ?_⟩
    change e.symm (e b) ∈ S
    rw [e.left_inv (mem_chart_source ℂ b)]
    exact hbS
  have hW : IsOpen W := e.isOpen_inter_preimage_symm hSo
  let F : ℂ → ℂ := f ∘ e.symm
  have hF (z : ℂ) (hz : z ∈ W \ {z₀}) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (e.symm z) ∧ ‖F z‖ ≤ C := by
    have hne : e.symm z ≠ b := by
      intro he
      apply hz.2
      change z = e b
      rw [← he, e.right_inv hz.1.1]
    exact hS hz.1.2 hne
  have hd : DifferentiableOn ℂ F (W \ {z₀}) := by
    intro z hz
    have hsymm : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ e.symm z := contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas b) hz.1.1
    exact (((hF z hz).1).comp z (hsymm.mdifferentiableAt (by simp))).differentiableAt.differentiableWithinAt
  have hbound : BddAbove (norm ∘ F '' (W \ {z₀})) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hF z hz).2
  let w := limUnder (𝓝[≠] z₀) F
  have hdF : DifferentiableAt ℂ (update F z₀ w) z₀ :=
    (Complex.differentiableOn_update_limUnder_of_bddAbove (hW.mem_nhds hz₀) hd hbound).differentiableAt
      (hW.mem_nhds hz₀)
  have hchart' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ e b :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas b)
      (mem_chart_source ℂ b)
  have hchart : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e b := hchart'.mdifferentiableAt (by simp)
  have hm := hdF.mdifferentiableAt.comp b hchart
  refine ⟨w, ?_⟩
  apply hm.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds (mem_chart_source ℂ b)] with y hy
  by_cases hyb : y = b
  · subst y
    simp [z₀]
  · have hyz : e y ≠ z₀ := by
      intro he
      apply hyb
      have hh := congrArg e.symm he
      simpa [z₀, e.left_inv hy, e.left_inv (mem_chart_source ℂ b)] using hh
    simp [hyb, hyz, F, e.left_inv hy]

end ComplexGeometry
