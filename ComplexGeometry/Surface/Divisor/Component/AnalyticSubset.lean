module

import ComplexGeometry.AnalyticSet.Regular.DiscreteAnalyticCurve
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
import ComplexGeometry.Manifold.Modification.ProperDominant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.PicardGroup

/-!
# Analytic subsets supported on a compact divisor of a surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.IsCompactDivisor

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] {ι : Type*} {L : LineCocycle E X ι} {t : L.sections}
  (T : IsCompactDivisor t)

include T in
/-- Pulling back to each normalization detects infinite analytic subsets
even when the original curve is singular or nonreduced. -/
theorem finite_analytic_subset (d : finrank ℂ E = 2) {Z : Set X} (hZ : IsAnalyticSubset E Z)
    (hs : Z ⊆ {x | t.val x = 0}) (hn : ∀ C : ↥(divisorComponents t), ¬ C.val ⊆ Z) :
    Z.Finite := by
  let P := fun j : ↥(divisorComponents t) ↦ T.normalization j d
  have hz (j) : ((P j).map ⁻¹' Z).Finite := by
    have ha := hZ.preimage (P j).holomorphic
    apply ha.finite_curve
    apply ha.dense_compl
    intro he
    apply hn j
    intro x hx
    obtain ⟨y,rfl⟩ := (P j).isNormalization.exists_point hx
    exact show y ∈ (P j).map ⁻¹' Z from he.symm ▸ mem_univ y
  have : Finite ↥(divisorComponents t) := T.finite.to_subtype
  apply (Set.finite_iUnion (fun j ↦ (hz j).image (P j).map)).subset
  intro x hx
  obtain ⟨j,hj⟩ := T.exists_component (hs hx)
  obtain ⟨y,rfl⟩ := (P j).isNormalization.exists_point hj
  exact mem_iUnion.mpr ⟨j,y,hx,rfl⟩

end ComplexGeometry.LineCocycle.IsCompactDivisor
