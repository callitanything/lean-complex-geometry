module

public import ComplexGeometry.Sheaf.Stein.CoordinateBidisc
public import ComplexGeometry.Surface.Blowup.PointBlowupAtlas
import ComplexGeometry.Sheaf.Open.Restriction.OpenPresentation
import ComplexGeometry.Surface.Blowup.Chart.LocalCoordinates
import ComplexGeometry.Surface.Blowup.Chart.Overlap

/-!
# A common annulus for the two affine blow-up charts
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

omit [T1Space X] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem mem_overlap_of_annulus (ht : bidisc r 3 ⊆ (coord e a false).target)
    {x z : ℂ} (hx : ‖x‖ < r/2) (hz : (2 : ℝ)⁻¹ ≤ ‖z‖) (hz' : ‖z‖ ≤ 2) :
    (x,z) ∈ (coord e a false).target ∧ (coord e a false).symm (x,z) ∈
      coordinateBidisc (coord e a false) r 3 ⊓ coordinateBidisc (coord e a true) r 3 := by
  have hp : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz
  have hr : 0 < r := by linarith [norm_nonneg x]
  have hb : (x,z) ∈ bidisc r 3 := mem_bidisc.mpr ⟨by change ‖x‖ < r; linarith,by
    change ‖z‖ < 3; linarith⟩
  let p := (coord e a false).symm (x,z)
  have h₁ : p ∈ (coord e a false).source := (coord e a false).map_target (ht hb)
  have h₂ : coord e a false p = (x,z) := (coord e a false).right_inv (ht hb)
  refine ⟨ht hb,⟨h₁,show coord e a false p ∈ bidisc r 3 from h₂.symm ▸ hb⟩,?_,?_⟩
  · apply (mem_coord_true_iff e a h₁).mpr
    rw [h₂]
    exact norm_pos_iff.mp hp
  · change coord e a true p ∈ bidisc r 3
    rw [coord_true_of_mem_false e a h₁,h₂,mem_bidisc]
    change ‖x*z‖ < r ∧ ‖z⁻¹‖ < 3
    constructor
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hz' (norm_nonneg x)).trans_lt (by linarith)
    · rw [norm_inv]
      have h := one_div_le_one_div_of_le (by norm_num) hz
      rw [one_div,one_div,inv_inv] at h
      exact h.trans_lt (by norm_num)

theorem analyticAt_overlap (ht : bidisc r 3 ⊆ (coord e a false).target)
    {f : PointBlowup e a → ℂ}
    (hf : ∀ p ∈ coordinateBidisc (coord e a false) r 3 ⊓ coordinateBidisc (coord e a true) r 3,
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f p)
    (x : ℂ) (hx : ‖x‖ < r/2) (z : ℂ) (hz : (2 : ℝ)⁻¹ ≤ ‖z‖) (hz' : ‖z‖ ≤ 2) :
    AnalyticAt ℂ (f ∘ (coord e a false).symm) (x,z) := by
  obtain ⟨h,h'⟩ := mem_overlap_of_annulus e a ht hx hz hz'
  exact analyticAt_of_contMDiffAt ((hf _ h').comp _ (contMDiffAt_coord_symm e a false h))

end PointBlowup

end ComplexGeometry
