module

public import ComplexGeometry.Curve.Germ.CurveOrder
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# A coordinate centered at a point of a smooth curve

The coordinate is used only on the source of its chart. The order
comparisons involve eventual equalities, so they are independent of
all representatives outside this open.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B]
  {f : B → ℂ} {b : B} {n : ℕ}

/-- Local parameter given by the preferred chart, centered at its base point. -/
def curveParameter (b x : B) : ℂ := chartAt ℂ b x - chartAt ℂ b b

omit [IsManifold 𝓘(ℂ) ∞ B] in
@[simp] theorem curveParameter_self (b : B) : curveParameter b b = 0 := by
  simp [curveParameter]

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem curveParameter_eq_zero_iff {x : B} (hx : x ∈ (chartAt ℂ b).source) :
    curveParameter b x = 0 ↔ x = b := by
  rw [curveParameter, sub_eq_zero]
  exact ⟨(chartAt ℂ b).injOn hx (mem_chart_source ℂ b), congrArg _⟩

theorem contMDiffOn_curveParameter (b : B) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ (curveParameter b) (chartAt ℂ b).source := by
  exact (contMDiffOn_chart (I := 𝓘(ℂ)) (x := b)).sub contMDiffOn_const

theorem contMDiffAt_curveParameter (b : B) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (curveParameter b) b := by
  exact (contMDiffOn_curveParameter b b (mem_chart_source ℂ b)).contMDiffAt
    ((chartAt ℂ b).open_source.mem_nhds (mem_chart_source ℂ b))

omit [IsManifold 𝓘(ℂ) ∞ B] in
@[simp] theorem curveOrderAt_curveParameter (b : B) :
    curveOrderAt (curveParameter b) b = 1 := by
  unfold curveOrderAt
  have he : (curveParameter b ∘ (chartAt ℂ b).symm) =ᶠ[𝓝 (chartAt ℂ b b)]
      (fun z ↦ z - chartAt ℂ b b) := by
    filter_upwards [(chartAt ℂ b).open_target.mem_nhds
      ((chartAt ℂ b).map_source (mem_chart_source ℂ b))] with z hz
    simp [curveParameter, (chartAt ℂ b).right_inv hz]
  rw [analyticOrderAt_congr he]
  exact analyticOrderAt_id_sub_const_self

theorem natCast_le_curveOrderAt (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f b) :
    (n : ℕ∞) ≤ curveOrderAt f b ↔
      ∃ g : B → ℂ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g b ∧
        ∀ᶠ z in 𝓝 b, f z = curveParameter b z ^ n * g z := by
  constructor
  · intro h
    have ha := (analyticAt_symm_curveChart_iff (f := f) b (mem_chart_source ℂ b)).mpr hf
    obtain ⟨G, hG, hfact⟩ := (natCast_le_analyticOrderAt ha).mp h
    let g : B → ℂ := G ∘ chartAt ℂ b
    have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (chartAt ℂ b) b :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas b) (mem_chart_source ℂ b)
    have hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g b := hG.contDiffAt.contMDiffAt.comp b hc
    refine ⟨g, hg, ?_⟩
    have hh := hc.continuousAt.eventually hfact
    filter_upwards [hh, (chartAt ℂ b).open_source.mem_nhds (mem_chart_source ℂ b)] with z hz hz'
    simpa [g, curveParameter, (chartAt ℂ b).left_inv hz', smul_eq_mul] using hz
  · rintro ⟨g, hg, hfg⟩
    have he := curveOrderAt_congr hfg
    have hpow : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z ↦ curveParameter b z ^ n) b :=
      (contDiff_id.pow n).contMDiff.contMDiffAt.comp b (contMDiffAt_curveParameter b)
    rw [curveOrderAt_mul hpow hg,
      curveOrderAt_pow (contMDiffAt_curveParameter b), curveOrderAt_curveParameter] at he
    rw [he]
    simp

theorem curveOrderAt_eq_natCast (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f b) :
    curveOrderAt f b = n ↔
      ∃ g : B → ℂ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g b ∧ g b ≠ 0 ∧
        ∀ᶠ z in 𝓝 b, f z = curveParameter b z ^ n * g z := by
  constructor
  · intro h
    have ha := (analyticAt_symm_curveChart_iff (f := f) b (mem_chart_source ℂ b)).mpr hf
    obtain ⟨G, hG, hG0, hfact⟩ := ha.analyticOrderAt_eq_natCast.mp h
    let g : B → ℂ := G ∘ chartAt ℂ b
    have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (chartAt ℂ b) b :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas b) (mem_chart_source ℂ b)
    have hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g b := hG.contDiffAt.contMDiffAt.comp b hc
    refine ⟨g, hg, hG0, ?_⟩
    have hh := hc.continuousAt.eventually hfact
    filter_upwards [hh, (chartAt ℂ b).open_source.mem_nhds (mem_chart_source ℂ b)] with z hz hz'
    simpa [g, curveParameter, (chartAt ℂ b).left_inv hz', smul_eq_mul] using hz
  · rintro ⟨g, hg, hg0, hfg⟩
    have he := curveOrderAt_congr hfg
    have hpow : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z ↦ curveParameter b z ^ n) b :=
      (contDiff_id.pow n).contMDiff.contMDiffAt.comp b (contMDiffAt_curveParameter b)
    rw [curveOrderAt_mul hpow hg,
      curveOrderAt_pow (contMDiffAt_curveParameter b), curveOrderAt_curveParameter,
      (curveOrderAt_eq_zero hg).mpr hg0] at he
    simpa using he

end ComplexGeometry
