module

public import ComplexGeometry.AnalyticSet.Period.DiscFilling
import ComplexGeometry.Manifold.Covering.Basic
import ComplexGeometry.AnalyticSet.AnalyticSubsetTrace
public import ComplexGeometry.AnalyticSet.Basic
import ComplexGeometry.AnalyticSet.Complement.AnalyticHomology

/-!
# Extension of periods by tests on filling discs

It suffices to test discs that are straight in a chart. Neither test
requires regularity of the center on the analytic set.
-/

public section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {R : Type*} [AddCommGroup R]

variable {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [PreconnectedSpace X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Opens X}
  {L : FirstHomology U →+ R}

namespace IsAnalyticComplement

variable (h : IsAnalyticComplement E F U) (hn : (U : Set X).Nonempty)
include h hn

theorem existsUnique_period_of_chartDiscs (hd : ZeroOnChartDiscs E L) :
    ∃! M : FirstHomology X →+ R, M.comp
      (FirstHomology.map (⟨Subtype.val,continuous_subtypeVal⟩ : C(U,X))) = L := by
  let : ConnectedSpace X := ⟨hn.to_subtype.map Subtype.val⟩
  let := ChartedSpace.locallyPathConnectedSpace E X
  let : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  let := h.pathConnected hn
  let : LocallyPathConnectedSpace U := U.isOpen.locallyPathConnectedSpace
  have hp := hasPeriodPotential_of_real_model E L
  obtain ⟨M,_,he⟩ := hp.exists_extension (h.connectedTrace hn)
    (h.locallyZero_of_chartDiscs hp hd)
  exact ⟨M,he,fun N hN ↦ h.injective_restriction hn R (hN.trans he.symm)⟩

theorem existsUnique_period_iff_fillingDiscs :
    (∃! M : FirstHomology X →+ R, M.comp
      (FirstHomology.map (⟨Subtype.val,continuous_subtypeVal⟩ : C(U,X))) = L) ↔
      ZeroOnFillingDiscs E L := by
  constructor
  · rintro ⟨M,hM,_⟩
    exact zeroOnFillingDiscs_of_extension E M hM
  · exact fun hd ↦ h.existsUnique_period_of_chartDiscs hn hd.chartDiscs

theorem existsUnique_period_iff_chartDiscs :
    (∃! M : FirstHomology X →+ R, M.comp
      (FirstHomology.map (⟨Subtype.val,continuous_subtypeVal⟩ : C(U,X))) = L) ↔
      ZeroOnChartDiscs E L :=
  ⟨fun he ↦ ((h.existsUnique_period_iff_fillingDiscs hn).mp he).chartDiscs,
    h.existsUnique_period_of_chartDiscs hn⟩

end IsAnalyticComplement

variable [FiniteDimensional ℂ E] (h : IsAnalyticSubset E ((U : Set X)ᶜ : Set X))
  (hn : (U : Set X).Nonempty)
include h hn

theorem IsAnalyticSubset.existsUnique_period_iff_fillingDiscs :
    (∃! M : FirstHomology X →+ R, M.comp
      (FirstHomology.map (⟨Subtype.val,continuous_subtypeVal⟩ : C(U,X))) = L) ↔
      ZeroOnFillingDiscs E L :=
  h.isAnalyticComplement.existsUnique_period_iff_fillingDiscs hn

theorem IsAnalyticSubset.existsUnique_period_iff_chartDiscs :
    (∃! M : FirstHomology X →+ R, M.comp
      (FirstHomology.map (⟨Subtype.val,continuous_subtypeVal⟩ : C(U,X))) = L) ↔
      ZeroOnChartDiscs E L :=
  h.isAnalyticComplement.existsUnique_period_iff_chartDiscs hn

end ComplexGeometry
