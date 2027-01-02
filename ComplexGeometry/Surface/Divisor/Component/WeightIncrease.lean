module

public import ComplexGeometry.Surface.Divisor.Component.WeightedComponents
import ComplexGeometry.Curve.Germ.ProductOrders
import ComplexGeometry.Divisor.DefiningSection.DefiningDivision
import ComplexGeometry.Surface.Divisor.Cohomology.CompactComponentInduction
import ComplexGeometry.Surface.Divisor.Component.ComponentDivisibility

/-!
# Bounding the sum of component weights and increasing it by one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.IsCompactDivisor

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type*} {L : LineCocycle E X ι} {t : L.sections}
  (T : IsCompactDivisor t)
  {κ : Type*} {D : LineCocycle E X κ} {s : D.sections}
  [Fintype ↥(divisorComponents t)]

theorem sum_weightOn_le_of_dividesSection (h : DividesSection s t) :
    ∑ C, T.weightOn C s ≤ ∑ C, T.weightOn C t := by
  obtain ⟨f,hf⟩ := h
  apply Finset.sum_le_sum
  intro C _
  have ht := T.order_ne_top_of_subset (a := t) C (Subset.refl _)
  apply ENat.toNat_le_toNat _ ht
  rw [← congrArg (fun t' ↦ L.orderAlong t' (T.arc C)) hf,orderAlong_mapSections f s (T.transverse C).1]
  exact le_add_self

/-- Multiplication by a reduced component adds one, even if that
component was already in the support. -/
theorem sum_weightOn_tensor_component (C : ↥(divisorComponents t))
    (hs : {x | s.val x = 0} ⊆ {x | t.val x = 0}) :
    ∑ j, T.weightOn j (D.tensorSections (T.equations.line C) s (T.equations.sectionAt C)) =
      ∑ j, T.weightOn j s + 1 := by
  classical
  have hh (j : ↥(divisorComponents t)) :
      (T.equations.line C).orderAlong (T.equations.sectionAt C) (T.arc j) =
        if C = j then 1 else 0 := by
    split
    · subst j
      exact (T.transverse_equations C).1
    · rename_i hne
      exact (orderAlong_eq_zero (T.transverse j).1).mpr ((T.transverse_equations j).2 C hne)
  have ha (j : ↥(divisorComponents t)) :
      T.weightOn j (D.tensorSections (T.equations.line C) s (T.equations.sectionAt C)) =
        T.weightOn j s + if C = j then 1 else 0 := by
    rw [weightOn,weightOn,orderAlong_tensorSections s _ (T.transverse j).1,hh]
    split
    · rw [ENat.toNat_add (T.order_ne_top_of_subset j hs) (by simp), ENat.toNat_one]
    · simp
  simp only [ha,Finset.sum_add_distrib]
  simp

end ComplexGeometry.LineCocycle.IsCompactDivisor
