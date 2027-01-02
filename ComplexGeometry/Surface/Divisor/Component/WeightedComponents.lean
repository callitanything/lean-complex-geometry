module

import ComplexGeometry.Surface.Divisor.Component.ComponentDivisibility
public import ComplexGeometry.Divisor.Component.ComponentSections
import ComplexGeometry.Divisor.Weight.WeightedValues
public import ComplexGeometry.Divisor.Weight.WeightedOrder
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.Divisor.Component.SupportedWeights
import ComplexGeometry.Divisor.Weight.WeightedPower

/-!
# Weighted products for every section supported on a compact divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}

namespace LineCocycle

namespace IsCompactDivisor

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (D : IsCompactDivisor s) (C : ↥(divisorComponents s))

/-- Reduced equations for all the components, including those which
will have weight zero in a second divisor. -/
def equations : ComponentSections E {x | s.val x = 0} where
  hypersurface := D.hypersurface
  line i := (D.component i).reducedLine
  sectionAt i := (D.component i).reducedSection
  reduced i := (D.component i).isReduced_reducedSection

theorem transverse_equations :
    (D.equations.line C).orderAlong (D.equations.sectionAt C) (D.arc C) = 1 ∧
      ∀ i, i ≠ C → (D.equations.sectionAt i).val (D.arc C 0) ≠ 0 :=
  (D.equations.transverse_iff C (D.transverse C).1).mpr ⟨D.arc_mem C,D.transverse C⟩

theorem hasTransverseArcs :
    HasTransverseArcs D.equations.line D.equations.sectionAt :=
  fun i ↦ ⟨D.arc i,(D.transverse i).1,D.transverse_equations i⟩

variable [Fintype ↥(divisorComponents s)]

/-- The effective divisor with prescribed multiplicities on this support. -/
abbrev weighted (m : ↥(divisorComponents s) → ℕ) :=
  weightedSection D.equations.line D.equations.sectionAt m

theorem weighted_zero_iff (m : ↥(divisorComponents s) → ℕ) :
    (D.weighted m).val x = 0 ↔ ∃ i, 0 < m i ∧ x ∈ i.val := by
  have h := (presents_weightedSection D.equations.line D.equations.sectionAt m).ne_zero_iff x
  rw [← not_iff_not]
  simp only [not_exists,not_and,← (D.equations.reduced _).eq_zero_iff]
  simpa [Nat.pos_iff_ne_zero] using h

theorem weighted_subset (m : ↥(divisorComponents s) → ℕ) :
    {x | (D.weighted m).val x = 0} ⊆ {x | s.val x = 0} := by
  intro x hx
  obtain ⟨j,_,hj⟩ := (D.weighted_zero_iff m).mp hx
  exact component_zero j hj

theorem weightOn_weighted (m : ↥(divisorComponents s) → ℕ) :
    D.weightOn C (D.weighted m) = m C := by
  obtain ⟨h₁,h₂⟩ := D.transverse_equations C
  have ht := (presents_weightedSection D.equations.line D.equations.sectionAt m).orderAlong
    (D.transverse C).1 h₁ h₂
  exact (congrArg ENat.toNat ht).trans (ENat.toNat_natCast _)

/-- The coefficients of a section with support in the divisor come
from one fixed system of transverse discs, without a local factorization
hypothesis at the singular points. -/
theorem presents_of_subset (h : {x | a.val x = 0} ⊆ {x | s.val x = 0}) :
    Presents D.equations.line D.equations.sectionAt (fun j ↦ D.weightOn j a) a := by
  let m := fun j ↦ D.weightOn j a
  have hw := D.weighted_subset m
  exact (D.dividesSection_of_weightOn_le hw h (fun j ↦ (D.weightOn_weighted j m).le)).exists_iso
    (D.dividesSection_of_weightOn_le h hw (fun j ↦ (D.weightOn_weighted j m).ge))
    (D.of_subset hw).dense

theorem presents : Presents D.equations.line D.equations.sectionAt D.weight s :=
  D.presents_of_subset (Subset.refl _)

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
