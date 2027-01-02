module

public import ComplexGeometry.AnalyticSet.Meridian.Local.MeridianBox
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar

/-!
# A product box in a prescribed hypersurface chart

Shrink the chart so that the first coordinate runs over a disk. The
center slice is recorded in the original coordinates for computing
the order of a section.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Metric UpperDisc

variable {X : Type} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℂ F] {U : Opens X} {x : X}

omit [NormedSpace ℂ F] in
theorem exists_meridianBox_of_chart (e : OpenPartialHomeomorph X (ℂ × F))
    (hx : x ∈ e.source) (hz : (e x).1 = 0)
    (hu : ∀ᶠ y in 𝓝 x, y ∈ U ↔ (e y).1 ≠ 0)
    {V : Set (ℂ × F)} (hv : V ∈ 𝓝 (e x)) :
    ∃ (r : ℝ) (hr : 0 < r) (A : MeridianBox U (ball (e x).2 r)),
      ball (e x) r ⊆ e.target ∩ V ∧ x ∈ A.patch ∧
      ∀ z : disc, (A.slice ⟨(e x).2, mem_ball_self hr⟩ z).val =
        e.symm ((r : ℂ) * z.val, (e x).2) := by
  obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.mp hu
  let T : Set (ℂ × F) := (e.target ∩ e.symm ⁻¹' O) ∩ V
  have hTo : IsOpen (e.target ∩ e.symm ⁻¹' O) := e.isOpen_inter_preimage_symm hOo
  have hxT : e x ∈ e.target ∩ e.symm ⁻¹' O :=
    ⟨e.map_source hx, by simpa [e.left_inv hx] using hxO⟩
  have hT : T ∈ 𝓝 (e x) := inter_mem (hTo.mem_nhds hxT) hv
  obtain ⟨r, hr, hrT⟩ := Metric.mem_nhds_iff.mp hT
  let S : Set (ℂ × F) := Metric.ball (0 : ℂ) r ×ˢ Metric.ball (e x).2 r
  have hS : S ⊆ T := by
    have hh : S = Metric.ball (e x) r := by
      dsimp [S]
      rw [ball_prod_same]
      congr 1
      exact Prod.ext hz.symm rfl
    rw [hh]
    exact hrT
  let W : Set X := e.source ∩ e ⁻¹' S
  have hWo : IsOpen W := e.isOpen_inter_preimage (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hxW : x ∈ W := ⟨hx, by exact ⟨by simp [hz, hr], Metric.mem_ball_self hr⟩⟩
  have huW (y : X) (hy : y ∈ W) : y ∈ U ↔ (e y).1 ≠ 0 := by
    apply hO
    have hh := (hS hy.2).1.2
    change e.symm (e y) ∈ O at hh
    rw [e.left_inv hy.1] at hh
    exact hh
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
  have hkt (z : D) : k z ∈ e.target := (hS (hkS z)).1.1
  let f (z : D) : X := e.symm (k z)
  have hfsource (z : D) : f z ∈ e.source := e.map_target (hkt z)
  have hfk (z : D) : e (f z) = k z := e.right_inv (hkt z)
  have hfW (z : D) : f z ∈ W := ⟨hfsource z, by rw [mem_preimage, hfk]; exact hkS z⟩
  have hfU (z : D) : f z ∈ U := (huW _ (hfW z)).2 (by rw [hfk]; exact hk0 z)
  let Q := ((Subtype.val : U → X) ⁻¹' W)
  let j : D ≃ₜ Q :=
    { toFun := fun z => ⟨⟨f z, hfU z⟩, hfW z⟩
      invFun := fun y =>
        (⟨(e y.val.val).1 / r, by
            have hy : (e y.val.val).1 ≠ 0 := (huW _ y.property).1 y.val.property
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
        exact e.left_inv y.property.1
      continuous_toFun := by
        have hk : Continuous k := (continuous_const.mul
          (continuous_subtypeVal.comp continuous_fst)).prodMk (continuous_subtypeVal.comp continuous_snd)
        have hfc : Continuous f := e.continuousOn_symm.comp_continuous hk hkt
        exact (hfc.subtype_mk hfU).subtype_mk hfW
      continuous_invFun := by
        have hc : Continuous (fun y : Q ↦ e y.val.val) :=
          e.continuousOn.comp_continuous
            (continuous_subtypeVal.comp continuous_subtypeVal) (fun y ↦ y.property.1)
        exact ((hc.fst.div_const (r : ℂ)).subtype_mk _).prodMk (hc.snd.subtype_mk _) }
  let A : MeridianBox U (ball (e x).2 r) := {
    patch := ⟨W, hWo⟩
    chart := j
    center := by
      intro y hy hyn
      have hy0 : (e y).1 = 0 := by
        by_contra hz
        exact hyn ((huW y hy).mpr hz)
      let b : ball (e x).2 r := ⟨(e y).2, hy.2.2⟩
      refine ⟨b, ?_⟩
      have ht : Tendsto (fun z : ℂ ↦ ((r : ℂ) * z, (e y).2)) (𝓝 0) (𝓝 (e y)) := by
        have hc : Continuous (fun z : ℂ ↦ ((r : ℂ) * z, (e y).2)) :=
          (continuous_const.mul continuous_id).prodMk continuous_const
        have hh : Tendsto (fun z : ℂ ↦ ((r : ℂ) * z, (e y).2)) (𝓝 0)
            (𝓝 ((r : ℂ) * 0, (e y).2)) := hc.continuousAt.tendsto
        have he : ((r : ℂ) * 0, (e y).2) = e y := by
          apply Prod.ext
          · simpa only [mul_zero] using hy0.symm
          · rfl
        rw [he] at hh
        exact hh
      have ht' : Tendsto (fun z : ℂ ↦ e.symm ((r : ℂ) * z, (e y).2)) (𝓝 0) (𝓝 y) := by
        have hh := ((e.continuousAt_symm (e.map_source hy.1)).tendsto).comp ht
        simpa only [e.left_inv hy.1, Function.comp_def] using hh
      exact ht'.comp Filter.tendsto_comap }
  refine ⟨r, hr, A, ?_, hxW, ?_⟩
  · intro z hz'
    have hz'' : z ∈ S := by
      have hh : S = Metric.ball (e x) r := by
        dsimp [S]
        rw [ball_prod_same]
        congr 1
        exact Prod.ext hz.symm rfl
      simpa only [hh] using hz'
    exact ⟨(hS hz'').1.1, (hS hz'').2⟩
  · intro z
    rfl

end ComplexGeometry
