module

import ComplexGeometry.Manifold.UpperHalfPlane.UpperAtlasPullback
import ComplexGeometry.Topology.Period.Cocycle.PeriodRange
public import ComplexGeometry.Manifold.UpperHalfPlane.UpperAtlasPeriod
public import ComplexGeometry.Surface.Inoue.Family.Germ
import ComplexGeometry.Surface.Inoue.Action.Diagonal

/-!
# Computing the height period on an Inoue surface

Every presentation gives the same restricted period. Its image on
integral homology consists precisely of the logarithms of the slopes.
-/

public section

open Function Filter Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

universe u

open InouePlane

variable {Y : Type*} [TopologicalSpace Y] {H : Subgroup UpperAffine}
  {q : InouePlane → Y} (hq : IsQuotientCoveringMap q H)

theorem IsCoverPeriod.mem_range_iff_log_slope {L : FirstHomology Y →+ ℝ}
    (h : IsCoverPeriod hq.isCoveringMap (Real.log ∘ height) L) (r : ℝ) :
    r ∈ L.range ↔ ∃ g : H, Real.log g.val.a = r := by
  rw [h.mem_range_iff_orbit hq base]
  apply exists_congr
  intro g
  have h₁ : height (g • base) = g.val.a * height base := height_smul g.val base
  rw [comp_apply,comp_apply,h₁,Real.log_mul g.val.pos.ne' (height_pos _).ne',add_sub_cancel_right]

variable {M X : Type u} {E F : Type*} [TopologicalSpace M] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M] [PathConnectedSpace M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F X]
  (W : UpperAtlas 𝓘(ℂ,E) M)

theorem UpperAtlas.isCoverPeriod_inoue (f : C(X,M))
    (h : ∀ i x, f x ∈ W.domain i → IsInoueGerm F (W.w i ∘ f) x)
    {p : InouePlane → X} (hH : IsInoueGroup H) (hp : IsQuotientCoveringMap p H)
    (hd : IsLocalDiffeomorph 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,F) ∞ p) :
    IsCoverPeriod hp.isCoveringMap (Real.log ∘ height) (W.logPeriod.comp (FirstHomology.map f)) := by
  apply W.isCoverPeriod_comp
  intro z
  let i := f (p z)
  obtain ⟨a,ha⟩ := h i (p z) (W.mem i) hH hp hd z rfl
  refine ⟨i,W.mem i,Real.log a.a,?_⟩
  filter_upwards [ha] with y hy
  rw [show W.w i (f (p y)) = a.act y.val.1 from hy]
  exact a.act_log (height_pos y)

theorem UpperAtlas.exists_positive_of_inoue (f : C(X,M)) (hX : IsInoueSurface F X)
    (h : ∀ i x, f x ∈ W.domain i → IsInoueGerm F (W.w i ∘ f) x) :
    ∃ c, 0 < W.logPeriod (FirstHomology.map f c) := by
  obtain ⟨_,H,p,hH,hp,hd⟩ := hX
  obtain ⟨a,ha,hg,_⟩ := hH.expanding.scale
  have hL := W.isCoverPeriod_inoue f h hH hp hd
  obtain ⟨c,hc⟩ := (hL.mem_range_iff_log_slope hp (Real.log a.a)).mpr ⟨⟨a,ha⟩,rfl⟩
  exact ⟨c,lt_of_lt_of_eq (Real.log_pos hg) hc.symm⟩

end ComplexGeometry
