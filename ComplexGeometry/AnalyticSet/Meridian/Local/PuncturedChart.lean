module

public import ComplexGeometry.Fibration.PuncturedDisc.PuncturedDiscLift
public import ComplexGeometry.Manifold.Covering.Lift.LocalLift

/-!
# A product neighborhood in the complement of a smooth hypersurface
-/

public section

open Function Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

variable {E I X F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace I] [TopologicalSpace X] [ChartedSpace I X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {C : ModelWithCorners ℂ E I}

/-- Shrink at a point of the omitted hypersurface. The first coordinate
is transverse, and every punctured slice is a holomorphic map. -/
theorem exists_punctured_chart {U : Opens X} {x : X} (hx : x ∉ U)
    (e : PartialDiffeomorph C 𝓘(ℂ, ℂ × F) X (ℂ × F) ∞)
    (he : x ∈ e.source) (hu : ∀ y ∈ e.source, y ∈ U ↔ (e y).1 ≠ 0)
    {V : Set X} (hv : V ∈ 𝓝 x) :
    ∃ (W : Set X) (r : ℝ), IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧ 0 < r ∧
      ∃ j : UpperDisc.disc × Metric.ball (e x).2 r ≃ₜ
          ((Subtype.val : U → X) ⁻¹' W),
        ∀ b, ContMDiff 𝓘(ℂ, ℂ) C ∞ (fun z ↦ (j (z, b)).val) := by
  obtain ⟨O, hOV, hOo, hxO⟩ := mem_nhds_iff.mp hv
  have hx0 : (e x).1 = 0 := by
    by_contra hh
    exact hx ((hu x he).2 hh)
  let T : Set (ℂ × F) := e.target ∩ e.symm ⁻¹' O
  have hTo : IsOpen T := e.toOpenPartialHomeomorph.isOpen_inter_preimage_symm hOo
  have hxT : e x ∈ T := ⟨e.map_source he, by simpa [e.left_inv he] using hxO⟩
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.mp hTo (e x) hxT
  let S : Set (ℂ × F) := Metric.ball (0 : ℂ) r ×ˢ Metric.ball (e x).2 r
  have hS : S ⊆ T := by
    have hh : S = Metric.ball (e x) r := by
      dsimp [S]
      rw [ball_prod_same]
      congr 1
      exact Prod.ext hx0.symm rfl
    rw [hh]
    exact hrT
  let W : Set X := e.source ∩ e ⁻¹' S
  have hWo : IsOpen W := e.toOpenPartialHomeomorph.isOpen_inter_preimage (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hxW : x ∈ W := by
    refine ⟨he, ?_⟩
    exact ⟨by simp [hx0, hr], Metric.mem_ball_self hr⟩
  have hWV : W ⊆ V := by
    intro y hy
    have hh := hS hy.2
    have : e.symm (e y) ∈ O := hh.2
    have hh' : e.symm.toPartialEquiv (e y) = y := e.left_inv hy.1
    rw [hh'] at this
    exact hOV this
  refine ⟨W, r, hWo, hxW, hWV, hr, ?_⟩
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
  let D := UpperDisc.disc × Metric.ball (e x).2 r
  let k (z : D) : ℂ × F := ((r : ℂ) * z.1.val, z.2.val)
  have hkS (z : D) : k z ∈ S := by
    constructor
    · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      change r * ‖z.1.val‖ < r
      have hz : ‖z.1.val‖ < 1 := z.1.property.2
      nlinarith
    · exact z.2.property
  have hk0 (z : D) : (k z).1 ≠ 0 := mul_ne_zero hrC z.1.property.1
  have hkt (z : D) : k z ∈ e.target := (hS (hkS z)).1
  let f (z : D) : X := e.symm (k z)
  have hfsource (z : D) : f z ∈ e.source := e.map_target (hkt z)
  have hfk (z : D) : e (f z) = k z := e.right_inv (hkt z)
  have hfW (z : D) : f z ∈ W := ⟨hfsource z, by rw [mem_preimage, hfk]; exact hkS z⟩
  have hfU (z : D) : f z ∈ U := (hu _ (hfsource z)).2 (by rw [hfk]; exact hk0 z)
  let Q := ((Subtype.val : U → X) ⁻¹' W)
  let j : D ≃ₜ Q :=
    { toFun := fun z => ⟨⟨f z, hfU z⟩, hfW z⟩
      invFun := fun y =>
        (⟨(e y.val.val).1 / r, by
            have hy : (e y.val.val).1 ≠ 0 := (hu _ y.property.1).1 y.val.property
            have hyb : (e y.val.val).1 ∈ Metric.ball (0 : ℂ) r := y.property.2.1
            constructor
            · exact div_ne_zero hy hrC
            · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
              apply (div_lt_one hr).2
              simpa [Metric.mem_ball, dist_zero_right] using hyb⟩,
         ⟨(e y.val.val).2, y.property.2.2⟩)
      left_inv := by
        intro z
        apply Prod.ext <;> apply Subtype.ext
        · change (e (f z)).1 / r = z.1.val
          rw [hfk]
          simp [k, hrC]
        · change (e (f z)).2 = z.2.val
          rw [hfk]
      right_inv := by
        intro y
        apply Subtype.ext
        apply Subtype.ext
        change f _ = y.val.val
        dsimp [f, k]
        rw [mul_div_cancel₀ _ hrC]
        have hh : e.symm.toPartialEquiv (e y.val.val) = y.val.val := e.left_inv y.property.1
        exact hh
      continuous_toFun := by
        have hk : Continuous k := (continuous_const.mul
          (continuous_subtypeVal.comp continuous_fst)).prodMk (continuous_subtypeVal.comp continuous_snd)
        have hfc : Continuous f := e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous hk hkt
        exact (hfc.subtype_mk hfU).subtype_mk hfW
      continuous_invFun := by
        have hc : Continuous (fun y : Q ↦ e y.val.val) :=
          e.toOpenPartialHomeomorph.continuousOn.comp_continuous
            (continuous_subtypeVal.comp continuous_subtypeVal) (fun y ↦ y.property.1)
        exact ((hc.fst.div_const (r : ℂ)).subtype_mk _).prodMk (hc.snd.subtype_mk _) }
  refine ⟨j, fun b z ↦ ?_⟩
  apply (ContMDiffAt.subtypeVal_comp_iff U _ _).mp
  have hm : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × F) ∞
      (fun t : UpperDisc.disc ↦ k (t, b)) := by
    have h : ContDiff ℂ ∞ (fun w : ℂ ↦ ((r : ℂ) * w, b.val)) :=
      (contDiff_const.mul contDiff_id).prodMk contDiff_const
    exact h.contMDiff.comp contMDiff_subtypeVal
  exact (e.symm.isLocalDiffeomorphAt _ _ _ (hkt (z, b))).contMDiffAt.comp z
    (f := fun t ↦ k (t, b)) hm.contMDiffAt

end ComplexGeometry
