module

public import ComplexGeometry.Manifold.Open.OpenRestriction
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Coordinate balls in a complex manifold

A change of coordinates at the center may be kept when shrinking a
trivializing neighborhood. The ball is convex over the real numbers.
-/

public section

open Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable (D : Type*) [NormedAddCommGroup D] [NormedSpace ℂ D]
  {B : Type*} [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]

theorem exists_coordinate_ball {W : Opens B} {b : B} (hb : b ∈ W) :
    ∃ (U : Opens B) (V : Opens D) (r : ℝ),
      b ∈ U ∧ U ≤ W ∧ 0 < r ∧ (V : Set D) = Metric.ball (chartAt D b b) r ∧
      (U : Set B) ⊆ (chartAt D b).source ∧
      ∃ φ : U ≃ₘ⟮𝓘(ℂ, D), 𝓘(ℂ, D)⟯ V, ∀ y, (φ y).val = chartAt D b y.val := by
  let e := chartAt D b
  let S : Set B := (W : Set B) ∩ e.source
  have hS : IsOpen S := W.isOpen.inter e.open_source
  have hbS : b ∈ S := ⟨hb, mem_chart_source D b⟩
  have himage : IsOpen (e '' S) := e.isOpen_image_of_subset_source hS inter_subset_right
  have hcenter : e b ∈ e '' S := ⟨b, hbS, rfl⟩
  obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.mp (himage.mem_nhds hcenter)
  let V : Opens D := ⟨Metric.ball (e b) r, Metric.isOpen_ball⟩
  let U : Opens B := ⟨e.source ∩ e ⁻¹' (V : Set D), e.isOpen_inter_preimage V.isOpen⟩
  have hU : (U : Set B) ⊆ e.source := inter_subset_left
  have hUW : U ≤ W := by
    intro x hx
    obtain ⟨z, hz, he⟩ := hrS hx.2
    have : z = x := e.injOn hz.2 hx.1 he
    exact this ▸ hz.1
  have hUV : e '' (U : Set B) = V := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := hrS hz
      exact ⟨x, ⟨hx.2, hz⟩, rfl⟩
  let H : U ≃ₜ V := e.homeomorphOfImageSubsetSource hU hUV
  have hto : ContMDiff 𝓘(ℂ, D) 𝓘(ℂ, D) ∞ H := by
    apply (ContMDiff.subtypeVal_comp_iff V H).mp
    intro x
    change ContMDiffAt 𝓘(ℂ, D) 𝓘(ℂ, D) ∞ (fun z : U ↦ e z.val) x
    exact (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas b) x.property.1).comp x
      contMDiff_subtypeVal.contMDiffAt
  have hinv : ContMDiff 𝓘(ℂ, D) 𝓘(ℂ, D) ∞ H.symm := by
    apply (ContMDiff.subtypeVal_comp_iff U H.symm).mp
    intro z
    change ContMDiffAt 𝓘(ℂ, D) 𝓘(ℂ, D) ∞ (fun z : V ↦ e.symm z.val) z
    have hz : z.val ∈ e.target := by
      obtain ⟨x, hx, he⟩ := hrS z.property
      rw [← he]
      exact e.map_source hx.2
    exact (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas b) hz).comp z
      contMDiff_subtypeVal.contMDiffAt
  refine ⟨U, V, r, ?_, hUW, hr, rfl, hU, ?_⟩
  · exact ⟨mem_chart_source D b, Metric.mem_ball_self hr⟩
  · refine ⟨{ toEquiv := H.toEquiv, contMDiff_toFun := hto, contMDiff_invFun := hinv }, ?_⟩
    intro y
    rfl

theorem exists_convex_coordinates {W : Opens B} {b : B} (hb : b ∈ W) :
    ∃ (U : Opens B) (V : Opens D), b ∈ U ∧ U ≤ W ∧ Convex ℝ (V : Set D) ∧
      Nonempty (U ≃ₘ⟮𝓘(ℂ, D), 𝓘(ℂ, D)⟯ V) := by
  obtain ⟨U, V, r, hbU, hUW, hr, hV, _, ⟨φ, _⟩⟩ := exists_coordinate_ball D hb
  refine ⟨U, V, hbU, hUW, ?_, ⟨φ⟩⟩
  rw [hV]
  exact convex_ball _ _

end ComplexGeometry
