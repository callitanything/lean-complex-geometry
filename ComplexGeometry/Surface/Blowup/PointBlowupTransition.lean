module

public import ComplexGeometry.Surface.Blowup.PointBlowupAtlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Holomorphic transitions for point blow-ups
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
variable [T1Space X] [IsManifold 𝓘(ℂ, E) ∞ X]

theorem contMDiffAt_base_patch {j : X ⊕ Bool} {z : E} (hz : z ∈ (patch e a j).target) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (blowdown e a ∘ (patch e a j).symm) z := by
  cases j with
  | inl x =>
    change ContMDiffAt _ _ _ (chartAt E x).symm z
    exact contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hz.1
  | inr c =>
    have hp := (patch_inr_target e a).mp hz
    have he : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ × ℂ) ∞ e z :=
      contMDiffAt_iff_contDiffAt.mpr e.contDiff.contDiffAt
    have hm : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (model c) (e z) :=
      contMDiffAt_iff_contDiffAt.mpr (contDiff_model c).contDiffAt
    have hc := contMDiffAt_centeredChart_symm e a (z := model c (e z)) hp
    exact (hc.comp z (hm.comp z he)).congr_of_eventuallyEq
      (Eventually.of_forall fun v ↦ base_coord_symm e a c (e v))

theorem contMDiffAt_direction_patch {j : X ⊕ Bool} {z : E} (hz : z ∈ (patch e a j).target)
    (hb : ((patch e a j).symm z).base ∈ (centeredChart e a).source) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (PointReplacement.direction ∘ (patch e a j).symm) z := by
  cases j with
  | inl x =>
    have hn : ((patch e a (.inl x)).symm z).base ≠ a := hz.2
    exact (contMDiffAt_direction e a hb hn).comp z (contMDiffAt_base_patch e a hz)
  | inr c =>
    have hs : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun v ↦ (e v).2) z :=
      contMDiffAt_iff_contDiffAt.mpr (contDiff_snd.comp e.contDiff).contDiffAt
    apply ((contMDiffAt_angle_symm c _).comp z hs).congr_of_eventuallyEq
    exact ((patch e a (.inr c)).open_target.eventually_mem hz).mono fun _ hv ↦
      direction_coordInv e a ((patch_inr_target e a).mp hv)

variable {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace Y] [ChartedSpace F Y] {f : Y → PointBlowup e a} {y : Y}

theorem contMDiffAt_patch_comp {j : X ⊕ Bool} (hy : f y ∈ (patch e a j).source)
    (hb : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (blowdown e a ∘ f) y)
    (hd : (f y).base ∈ (centeredChart e a).source →
      ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ (PointReplacement.direction ∘ f) y) :
    ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (patch e a j ∘ f) y := by
  cases j with
  | inl x =>
    have h : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E x) (f y).base :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hy.2
    have hh := h.comp y hb
    exact hh
  | inr c =>
    have h₁ := (contMDiffAt_centeredChart e a (x := (f y).base) hy.1).comp y hb
    have ha : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (axis c) (centeredChart e a (f y).base) :=
      contMDiffAt_iff_contDiffAt.mpr (contDiff_axis c).contDiffAt
    have h₂ := (contMDiffAt_angle (c := c) (p := (f y).direction) hy.2).comp y (hd hy.1)
    have hm := (ha.comp y h₁).prodMk_space h₂
    have he : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ e.symm (coord e a c (f y)) :=
      contMDiffAt_iff_contDiffAt.mpr e.symm.contDiff.contDiffAt
    have hh := he.comp y hm
    exact hh

end PointBlowup

end ComplexGeometry
