module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Smooth paths with constant ends

Local joins in convex coordinate balls and smooth concatenation give
smooth paths between any two points of a connected smooth manifold.
-/

@[expose] public noncomputable section

open Function Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

open Real Metric

def SmoothlyJoined (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (x y : M) : Prop :=
  ∃ f : ℝ → M, ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) ∞ f ∧ (∀ t ≤ 0, f t = x) ∧ (∀ t ≥ 1, f t = y)

namespace SmoothlyJoined

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {x y z : M}

theorem refl : SmoothlyJoined E x x :=
  ⟨fun _ ↦ x,contMDiff_const,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩

theorem symm (h : SmoothlyJoined E x y) : SmoothlyJoined E y x := by
  obtain ⟨f,hf,hx,hy⟩ := h
  refine ⟨fun t ↦ f (1-t),hf.comp (show ContDiff ℝ ∞ (fun t : ℝ ↦ 1-t) from
    contDiff_const.sub contDiff_id).contMDiff,?_,?_⟩
  · exact fun t ht ↦ hy _ (by linarith)
  · exact fun t ht ↦ hx _ (sub_nonpos.mpr ht)

theorem trans (h : SmoothlyJoined E x y) (k : SmoothlyJoined E y z) : SmoothlyJoined E x z := by
  obtain ⟨f,hf,hx,hy⟩ := h
  obtain ⟨g,hg,hy',hz⟩ := k
  let p (t : ℝ) := if t ≤ 1/2 then f (3*t) else g (3*t-2)
  refine ⟨p,?_,fun t ht ↦ (ite_eq_left (by linarith : t ≤ 1/2)).trans (hx _ (by linarith)),
    fun t ht ↦ (ite_eq_right (by linarith : ¬ t ≤ 1/2)).trans (hz _ (by linarith))⟩
  have hs : ContDiff ℝ ∞ (fun t : ℝ ↦ 3*t) := contDiff_const.mul contDiff_id
  intro t
  rcases lt_or_ge t (2/3) with ht|ht
  · apply (hf.comp hs.contMDiff t).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with s hs'
    change p s = f (3*s)
    unfold p
    split
    · rfl
    · rw [hy' _ (by linarith),hy _ (by linarith)]
  · apply (hg.comp (hs.sub (contDiff_const (c := (2 : ℝ)))).contMDiff t).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (by linarith : 1/2 < t)] with s hs'
    exact ite_eq_right (not_le_of_gt hs')

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem eventually (x : M) : ∀ᶠ y in 𝓝 x, SmoothlyJoined E x y := by
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp e.open_target _ (e.map_source hx)
  filter_upwards [e.open_source.eventually_mem hx,
    (e.continuousAt hx).eventually (ball_mem_nhds (e x) hr)] with y hy hy'
  let p (t : ℝ) := (1 - smoothTransition t) • e x + smoothTransition t • e y
  have ht (t : ℝ) : p t ∈ e.target := hs ((convex_ball (e x) r) (mem_ball_self hr) hy'
    (sub_nonneg.mpr (smoothTransition.le_one t)) (smoothTransition.nonneg t) (sub_add_cancel _ _))
  have hv : ContDiff ℝ ∞ p := by
    have hc : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
    exact ((contDiff_const.sub hc).smul contDiff_const).add (hc.smul contDiff_const)
  refine ⟨e.symm ∘ p,fun t ↦ ?_,fun t h ↦ ?_,fun t h ↦ ?_⟩
  · exact (contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) (ht t)).comp t
      (hv.contMDiff t)
  · simp only [comp_apply,p,smoothTransition.zero_of_nonpos h,sub_zero,one_smul,zero_smul,
      add_zero,e.left_inv hx]
  · simp only [comp_apply,p,smoothTransition.one_of_one_le h,sub_self,zero_smul,one_smul,
      zero_add,e.left_inv hy]

theorem of_preconnectedSpace [PreconnectedSpace M] (x y : M) : SmoothlyJoined E x y := by
  have hc : IsLocallyConstant (SmoothlyJoined E x) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    filter_upwards [eventually (E := E) z] with t ht
    exact propext ⟨fun h ↦ h.trans ht.symm,fun h ↦ h.trans ht⟩
  exact (hc.apply_eq_of_preconnectedSpace x y).mp refl

end SmoothlyJoined

end ComplexGeometry
