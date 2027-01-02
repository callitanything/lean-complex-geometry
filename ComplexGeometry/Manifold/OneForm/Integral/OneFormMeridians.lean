module

public import ComplexGeometry.Manifold.OneForm.Cohomology.FirstDeRhamMap
public import ComplexGeometry.Manifold.UpperHalfPlane.UpperLogForm
public import ComplexGeometry.AnalyticSet.Meridian.Kernel.MeridianClasses
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import ComplexGeometry.AnalyticSet.Complement.AnalyticHomology
import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormCocycle
import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormRealization
import ComplexGeometry.Manifold.OneForm.Integral.OneFormNaturality
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction

/-!
# Extension of closed one-forms up to an exact form

Restriction is injective on classes. A class on the complement of an
analytic subset extends exactly when the periods on straight chart
meridians vanish. No regularity of the form at the deleted set is
asserted.
-/

@[expose] public noncomputable section

open Function Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

open TopologicalSpace

namespace IsAnalyticComplement

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Opens X}
  [PreconnectedSpace X] (h : IsAnalyticComplement E F U) (hn : (U : Set X).Nonempty)

include h hn

omit [FiniteDimensional ℂ E] in
theorem exact_of_restriction {β : RealOneForm E X} (hb : β.Closed)
    (he : (β.pullback E (Subtype.val : U → X)).Exact) : β.Exact := by
  let := ChartedSpace.locallyPathConnectedSpace E X
  let : ConnectedSpace X := ⟨hn.to_subtype.map Subtype.val⟩
  let : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  let := h.pathConnected hn
  let := isManifold_real E X
  obtain ⟨L,hL,-⟩ := hb.existsUnique_period
  have hv : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (Subtype.val : U → X) := contMDiff_subtypeVal
  have hz : L = 0 := h.injective_restriction hn ℝ ((hL.pullback hv).unique he.isPeriod_zero)
  rw [RealOneForm.exact_iff_isPeriod_zero,← hz]
  exact hL

variable [T2Space X] [SigmaCompactSpace X]

theorem exists_closed_form_iff_meridians {α : RealOneForm E U} {L : FirstHomology U →+ ℝ}
    (hl : α.IsPeriod L) :
    (∃ β : RealOneForm E X, β.Closed ∧
      (β.pullback E (Subtype.val : U → X) - α).Exact) ↔
      chartMeridians E U ⊆ (L.ker : Set (FirstHomology U)) := by
  let := ChartedSpace.locallyPathConnectedSpace E X
  let : ConnectedSpace X := ⟨hn.to_subtype.map Subtype.val⟩
  let : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  let := h.pathConnected hn
  let := isManifold_real E X
  have hv : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (Subtype.val : U → X) := contMDiff_subtypeVal
  rw [← h.existsUnique_period_iff_meridians hn]
  constructor
  · rintro ⟨β,hb,he⟩
    obtain ⟨K,hK,-⟩ := hb.existsUnique_period
    have hk := ((hK.pullback hv).exact_sub_iff hl).mp he
    exact ⟨K,hk,fun _ e ↦ h.injective_restriction hn ℝ (e.trans hk.symm)⟩
  · rintro ⟨K,hk,-⟩
    obtain ⟨β,hb,hK⟩ := exists_closed_form_of_character E K
    exact ⟨β,hb,((hK.pullback hv).exact_sub_iff hl).mpr hk⟩

theorem exists_closed_form_log [PathConnectedSpace U] (D : UpperAtlas 𝓘(ℂ,E) U) :
    ∃ β : RealOneForm E X, β.Closed ∧
      (β.pullback E (Subtype.val : U → X) - D.logForm).Exact :=
  (h.exists_closed_form_iff_meridians hn D.isPeriod_logForm).mpr
    (zeroOnChartDiscs_iff.mp D.zeroOnPuncturedDiscs.chartDiscs)

omit h hn [PreconnectedSpace X] in
theorem existsUnique_firstDeRham_iff_meridians [PathConnectedSpace X]
    [PathConnectedSpace U] [SigmaCompactSpace U] [IsManifold 𝓘(ℝ,E) ∞ X]
    (ha : IsAnalyticComplement E F U) (a : FirstDeRham E U) :
    (∃! b : FirstDeRham E X, firstDeRhamPullback E E
      (⟨Subtype.val,continuous_subtypeVal⟩ : C(U,X)) b = a) ↔
      chartMeridians E U ⊆ ((firstDeRhamEquiv E U a).ker : Set (FirstHomology U)) := by
  let i : C(U,X) := ⟨Subtype.val,continuous_subtypeVal⟩
  have hn' : (U : Set X).Nonempty := Set.nonempty_coe_sort.mp inferInstance
  have hi := ha.surjective_firstHomology_map hn'
  rw [← ha.existsUnique_period_iff_meridians hn']
  constructor
  · rintro ⟨b,hb,-⟩
    have he := (firstDeRhamEquiv_pullback (F := E) i b).symm.trans (congrArg (firstDeRhamEquiv E U) hb)
    exact ⟨_,he,fun _ e ↦ ha.injective_restriction hn' ℝ (e.trans he.symm)⟩
  · rintro ⟨L,hL,-⟩
    let b := (firstDeRhamEquiv E X).symm L
    have hb : firstDeRhamPullback E E i b = a := by
      apply (firstDeRhamEquiv E U).injective
      rw [firstDeRhamEquiv_pullback,show firstDeRhamEquiv E X b = L from
        (firstDeRhamEquiv E X).apply_symm_apply L]
      exact hL
    exact ⟨b,hb,fun _ e ↦ injective_firstDeRhamPullback hi (e.trans hb.symm)⟩

end IsAnalyticComplement

end ComplexGeometry
