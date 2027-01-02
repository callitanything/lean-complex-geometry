module

public import ComplexGeometry.AnalyticSet.Meridian.Local.Basic
import ComplexGeometry.AnalyticSet.Period.DiscCriterion
public import ComplexGeometry.AnalyticSet.Basic
public import ComplexGeometry.AnalyticSet.Period.DiscFilling
import ComplexGeometry.AnalyticSet.AnalyticSubsetTrace

/-!
# Meridian classes that test extension

A meridian is the image of one positive turn in the punctured
unit disc. The chart test uses only straight discs.
-/

@[expose] public section

open Set TopologicalSpace Metric
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {R : Type*} [AddCommGroup R]

variable {X : Type*} [TopologicalSpace X] (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] (U : Opens X)

def fillingMeridians : Set (FirstHomology U) :=
  {a | ∃ g : ℂ → X, ContMDiffOn 𝓘(ℂ) 𝓘(ℂ,E) ∞ g (ball 0 1) ∧ g 0 ∉ U ∧
    ∃ f : C(UpperDisc.disc,U), (∀ z, (f z).val = g z.val) ∧ UpperDisc.meridian f = a}

def chartMeridians : Set (FirstHomology U) :=
  {a | ∃ p : X, ∃ x ∈ (chartAt E p).target, (chartAt E p).symm x ∉ U ∧
    ∃ (v : E) (j : C(UpperDisc.disc,U)), ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j ∧
    (∀ t : UpperDisc.disc, t.val • v + x ∈ (chartAt E p).target) ∧
    (∀ t, (j t).val = (chartAt E p).symm (t.val • v + x)) ∧ UpperDisc.meridian j = a}

variable {E U} {L : FirstHomology U →+ R}

theorem zeroOnFillingDiscs_iff : ZeroOnFillingDiscs E L ↔
    fillingMeridians E U ⊆ (L.ker : Set (FirstHomology U)) := by
  constructor
  · rintro h _ ⟨g,hg,h₀,f,hf,rfl⟩
    exact (UpperDisc.zero_iff_meridian L f).mp (h g hg h₀ f hf)
  · intro h g hg h₀ f hf
    exact (UpperDisc.zero_iff_meridian L f).mpr (h ⟨g,hg,h₀,f,hf,rfl⟩)

theorem zeroOnChartDiscs_iff : ZeroOnChartDiscs E L ↔
    chartMeridians E U ⊆ (L.ker : Set (FirstHomology U)) := by
  constructor
  · rintro h _ ⟨p,x,hx,h₀,v,j,hj,ht,he,rfl⟩
    exact (UpperDisc.zero_iff_meridian L j).mp (h p x hx h₀ v j hj ht he)
  · intro h p x hx h₀ v j hj ht he
    exact (UpperDisc.zero_iff_meridian L j).mpr (h ⟨p,x,hx,h₀,v,j,hj,ht,he,rfl⟩)

variable [IsManifold 𝓘(ℂ,E) ∞ X] [PreconnectedSpace X]

theorem IsAnalyticComplement.existsUnique_period_iff_meridians
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (h : IsAnalyticComplement E F U) (hn : (U : Set X).Nonempty) :
    (∃! M : FirstHomology X →+ R, M.comp
      (FirstHomology.map (⟨Subtype.val,continuous_subtypeVal⟩ : C(U,X))) = L) ↔
      chartMeridians E U ⊆ (L.ker : Set (FirstHomology U)) :=
  (h.existsUnique_period_iff_chartDiscs hn).trans zeroOnChartDiscs_iff

theorem IsAnalyticSubset.existsUnique_period_iff_meridians [FiniteDimensional ℂ E]
    (h : IsAnalyticSubset E ((U : Set X)ᶜ : Set X)) (hn : (U : Set X).Nonempty) :
    (∃! M : FirstHomology X →+ R, M.comp
      (FirstHomology.map (⟨Subtype.val,continuous_subtypeVal⟩ : C(U,X))) = L) ↔
      chartMeridians E U ⊆ (L.ker : Set (FirstHomology U)) :=
  h.isAnalyticComplement.existsUnique_period_iff_meridians hn

end ComplexGeometry
