module

public import ComplexGeometry.Sheaf.Stein.CoordinateBidisc
public import ComplexGeometry.Surface.Blowup.PointBlowupCharts

/-!
# Pairs of coordinate bidiscs in any neighborhood of the exceptional fiber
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

open Metric

variable {r R : ℝ}

theorem exceptional_subset_bidiscPair (hr : 0 < r) (hR : 1 < R) :
    blowdown e a ⁻¹' {a} ⊆ ↑(coordinateBidisc (coord e a false) r R ⊔
      coordinateBidisc (coord e a true) r R : Opens (PointBlowup e a)) := by
  intro p hp
  change p.base = a at hp
  have hx : p.base ∈ (centeredChart e a).source := by rw [hp]; exact mem_centeredChart_source e a
  have hz : centeredChart e a p.base = 0 := by rw [hp,centeredChart_self]
  have hd (q : RiemannSphere) : ∃ c, q ∈ (angle c).source ∧ ‖angle c q‖ < R := by
    induction q using OnePoint.rec with
    | infty =>
      exact ⟨true,mem_angle infinity,by
        change ‖atInfinity infinity‖ < R
        simpa using zero_lt_one.trans hR⟩
    | coe z =>
      by_cases ht : ‖z‖ < R
      · exact ⟨false,mem_angle ↑z,by simpa using ht⟩
      have h := hR.trans_le (le_of_not_gt ht)
      have hn := norm_pos_iff.mp (zero_lt_one.trans h)
      refine ⟨true,?_,?_⟩
      · rw [angle_true,mem_atInfinity_source]
        exact fun e ↦ hn (OnePoint.coe_injective e)
      · rw [angle_true,atInfinity_coe,norm_inv]
        exact (inv_lt_one_of_one_lt₀ h).trans hR
  obtain ⟨c,hc,hz'⟩ := hd p.direction
  have hm : p ∈ coordinateBidisc (coord e a c) r R := by
    refine ⟨⟨hx,hc⟩,mem_bidisc.mpr ⟨?_,hz'⟩⟩
    change ‖axis c (centeredChart e a p.base)‖ < r
    rw [hz]
    cases c <;> simpa [axis] using hr
  cases c
  · exact Or.inl hm
  · exact Or.inr hm

theorem exists_bidiscPair {W : Opens (PointBlowup e a)}
    (hW : blowdown e a ⁻¹' {a} ⊆ W) (R : ℝ) :
    ∃ r > 0, ∀ c, bidisc r R ⊆ (coord e a c).target ∧
      coordinateBidisc (coord e a c) r R ≤ W := by
  let T := fun c ↦ (coord e a c).target ∩ (coord e a c).symm ⁻¹' (W : Set _)
  have ho (c) : IsOpen (T c) := (coord e a c).isOpen_inter_preimage_symm W.isOpen
  have hz (c) : ({0} : Set ℂ) ×ˢ closedBall (0 : ℂ) R ⊆ T c := by
    rintro ⟨x,z⟩ ⟨hx,_⟩
    have ht : (x,z) ∈ (coord e a c).target := by
      change model c (x,z) ∈ (centeredChart e a).target
      rw [(model_eq_zero c _).mpr hx]
      exact zero_mem_centeredChart_target e a
    exact ⟨ht,hW ((coord_symm_eq_center e a c ht).mpr hx)⟩
  obtain ⟨U,V,hU,_,hu,hv,h⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall (0 : ℂ) R) ((ho false).inter (ho true)) (subset_inter (hz false) (hz true))
  obtain ⟨r,hr,hu'⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hu (mem_singleton (0 : ℂ))))
  refine ⟨r,hr,fun c ↦ ?_⟩
  have hs : bidisc r R ⊆ T c := by
    intro x hx
    have he := h (show x ∈ U ×ˢ V from ⟨hu' hx.1,hv (ball_subset_closedBall hx.2)⟩)
    cases c
    · exact he.1
    · exact he.2
  refine ⟨hs.trans inter_subset_left,fun p hp ↦ ?_⟩
  have hw : (coord e a c).symm (coord e a c p) ∈ W := (hs hp.2).2
  rwa [(coord e a c).left_inv hp.1] at hw

end PointBlowup

end ComplexGeometry
