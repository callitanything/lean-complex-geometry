module

import ComplexGeometry.Surface.Blowup.DirectImage.Annulus
public import ComplexGeometry.Sheaf.Stein.CousinPair
public import ComplexGeometry.Sheaf.Stein.CoordinateBidisc
public import ComplexGeometry.Surface.Blowup.PointBlowupAtlas
import ComplexGeometry.Analysis.Cousin.ReciprocalCousin
import ComplexGeometry.Surface.Blowup.Chart.LocalCoordinates
import ComplexGeometry.Surface.Blowup.Chart.Overlap

/-!
# Splitting holomorphic functions after shrinking around the exceptional curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

namespace PointBlowup

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T1Space X] [IsManifold 𝓘(ℂ,E) ∞ X]

variable {r : ℝ}

theorem hasCousinSplitting (hr : 0 < r) (ht : bidisc r 3 ⊆ (coord e a false).target) :
    HasCousinSplitting E (coordinateBidisc (coord e a false) r 3)
      (coordinateBidisc (coord e a true) r 3)
      (coordinateBidisc (coord e a false) (r/4) 2)
      (coordinateBidisc (coord e a true) (r/4) 2) := by
  intro f hf
  obtain ⟨A,B,hA,hB,_,he⟩ := exists_reciprocal_cousin (by norm_num)
    (analyticAt_overlap e a ht hf)
  refine ⟨A ∘ coord e a false,B ∘ coord e a true,?_,?_,?_⟩
  · intro p hp
    have h := mem_bidisc.mp ((mem_coordinateBidisc _).mp hp).2
    have ha : AnalyticAt ℂ A (coord e a false p) :=
      hA _ _ (h.1.trans (by linarith)) h.2
    exact ha.contDiffAt.contMDiffAt.comp p (contMDiffAt_coord e a false hp.1)
  · intro p hp
    have h := mem_bidisc.mp ((mem_coordinateBidisc _).mp hp).2
    have hm : ‖(coord e a true p).1 * (coord e a true p).2‖ < r/2 := by
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left h.2.le (norm_nonneg _)).trans_lt ?_
      linarith [h.1]
    have hb : AnalyticAt ℂ B (coord e a true p) := hB _ _ hm h.2
    exact hb.contDiffAt.contMDiffAt.comp p (contMDiffAt_coord e a true hp.1)
  · intro p hp
    obtain ⟨hp₀,hp₁⟩ := hp
    have ht := coord_true_of_mem_false e a (p := p) hp₀.1
    have hn := (mem_coord_true_iff e a (p := p) hp₀.1).mp hp₁.1
    have h := mem_bidisc.mp ((mem_coordinateBidisc _).mp hp₀).2
    have h' := (mem_bidisc.mp ((mem_coordinateBidisc _).mp hp₁).2).2
    rw [ht] at h'
    change ‖(coord e a false p).2⁻¹‖ < 2 at h'
    rw [norm_inv,inv_lt_comm₀ (norm_pos_iff.mpr hn) (by norm_num)] at h'
    have hh := he _ _ (h.1.trans (by linarith)) h' h.2
    rw [Prod.mk.eta,Function.comp_apply,(coord e a false).left_inv hp₀.1] at hh
    rw [Function.comp_apply,Function.comp_apply,ht]
    exact hh

end PointBlowup

end ComplexGeometry
