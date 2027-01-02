module

import ComplexGeometry.Manifold.Covering.Basic
import ComplexGeometry.AnalyticSet.AnalyticSubsetTrace
public import ComplexGeometry.AnalyticSet.Basic
public import ComplexGeometry.AnalyticSet.Complement.AnalyticComplement
public import ComplexGeometry.AnalyticSet.Period.DiscPeriodTest
import ComplexGeometry.AnalyticSet.Complement.AnalyticHomology

/-!
# A disc test for characters on analytic complements

The character need not be given by a potential.
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {R : Type*} [AddCommGroup R]

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [PreconnectedSpace X] {U : Opens X} {L : FirstHomology U →+ R}

theorem IsAnalyticComplement.existsUnique_period_of_puncturedDiscs
    (h : IsAnalyticComplement E F U) (hn : (U : Set X).Nonempty)
    (hd : ZeroOnPuncturedDiscs 𝓘(ℂ,E) L) :
    ∃! M : FirstHomology X →+ R, M.comp
      (FirstHomology.map (⟨Subtype.val,continuous_subtypeVal⟩ : C(U,X))) = L := by
  let := h.pathConnected hn
  exact h.existsUnique_extension hn (hasPeriodPotential_of_real_model E L) hd

theorem IsAnalyticSubset.existsUnique_period_of_puncturedDiscs [FiniteDimensional ℂ E]
    (h : IsAnalyticSubset E ((U : Set X)ᶜ : Set X)) (hn : (U : Set X).Nonempty)
    (hd : ZeroOnPuncturedDiscs 𝓘(ℂ,E) L) :
    ∃! M : FirstHomology X →+ R, M.comp
      (FirstHomology.map (⟨Subtype.val,continuous_subtypeVal⟩ : C(U,X))) = L :=
  h.isAnalyticComplement.existsUnique_period_of_puncturedDiscs hn hd

end ComplexGeometry
