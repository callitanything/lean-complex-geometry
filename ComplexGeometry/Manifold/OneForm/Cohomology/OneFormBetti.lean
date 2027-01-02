module

import ComplexGeometry.Manifold.OneForm.Integral.OneFormNaturality
import ComplexGeometry.Topology.Betti.BettiCharacter
public import ComplexGeometry.Manifold.OneForm.Cohomology.ClosedOneForm
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormCocycle
import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormRealization
import ComplexGeometry.Topology.Betti.VerticalCharacter
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Closed forms when the first Betti number is zero or one
-/

@[expose] public noncomputable section

open Function Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

open Module

variable {M : Type*} [TopologicalSpace M]

theorem existsUnique_real_multiple_of_firstBettiNumber_le_one (hb : firstBettiNumber M ≤ 1)
    {L : FirstHomology M →+ ℝ} (hl : L ≠ 0) (K : FirstHomology M →+ ℝ) :
    ∃! c : ℝ, c • L = K := by
  rw [firstBettiNumber_eq_rank_homology_characters,Cardinal.toENat_le_one] at hb
  obtain ⟨v,hv⟩ := rank_le_one_iff.mp hb
  obtain ⟨a,ha⟩ := hv L
  obtain ⟨b,hb⟩ := hv K
  have h : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ha
    exact hl ha.symm
  have he : (b/a) • L = K := by rw [← ha,smul_smul,div_mul_cancel₀ _ h,hb]
  exact ⟨_,he,fun _ he' ↦ (smul_left_inj hl).mp (he'.trans he.symm)⟩

namespace RealOneForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [ConnectedSpace M] {α η : RealOneForm E M}

theorem Closed.exact_of_firstBettiNumber_eq_zero (h : α.Closed) (hb : firstBettiNumber M = 0) :
    α.Exact := by
  let := ChartedSpace.locallyPathConnectedSpace E M
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨L,hL,-⟩ := h.existsUnique_period
  have hz : L = 0 := (bettiNumber_eq_zero_iff_no_character 1).mp hb L
  exact exact_iff_isPeriod_zero.mpr (hz ▸ hL)

theorem Closed.existsUnique_smul_of_firstBettiNumber_le_one (h : α.Closed)
    (hn : ¬ α.Exact) (hb : firstBettiNumber M ≤ 1) (hη : η.Closed) :
    ∃! c : ℝ, (η - c • α).Exact := by
  let := ChartedSpace.locallyPathConnectedSpace E M
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨L,hL,-⟩ := h.existsUnique_period
  obtain ⟨K,hK,-⟩ := hη.existsUnique_period
  have hl : L ≠ 0 := fun e ↦ hn (exact_iff_isPeriod_zero.mpr (e ▸ hL))
  obtain ⟨c,hc,hc'⟩ := existsUnique_real_multiple_of_firstBettiNumber_le_one hb hl K
  exact ⟨c,(hK.exact_sub_iff (hL.smul c)).mpr hc.symm,fun d hd ↦
    hc' d ((hK.exact_sub_iff (hL.smul d)).mp hd).symm⟩

end RealOneForm

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [ConnectedSpace M]
  [SigmaCompactSpace M] [T2Space M]

theorem firstBettiNumber_eq_zero_iff_exact :
    firstBettiNumber M = 0 ↔ ∀ α : RealOneForm E M, α.Closed → α.Exact := by
  refine ⟨fun hb _ h ↦ h.exact_of_firstBettiNumber_eq_zero hb,fun h ↦ ?_⟩
  let := ChartedSpace.locallyPathConnectedSpace E M
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  apply (bettiNumber_eq_zero_iff_no_character 1).mpr
  intro L
  obtain ⟨α,hα,hl⟩ := exists_closed_form_of_character E L
  exact hl.unique (h α hα).isPeriod_zero

end ComplexGeometry
