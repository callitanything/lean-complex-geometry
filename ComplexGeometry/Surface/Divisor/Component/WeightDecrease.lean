module

public import ComplexGeometry.Surface.Divisor.Component.SupportedWeights
import ComplexGeometry.AnalyticSet.Hypersurface.ContainedHypersurface
import ComplexGeometry.Divisor.Arc.ArcOrderSum
import ComplexGeometry.Divisor.DefiningSection.DefiningDivision
import ComplexGeometry.Divisor.Residual.ResidualValue
import ComplexGeometry.Surface.Divisor.Cohomology.CompactComponentInduction

/-!
# Strict decrease of component weights under removal of a nonempty factor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.IsCompactDivisor

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι κ μ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {J : LineCocycle E X μ} {s : L.sections} {a : K.sections} {t : J.sections}
  (D : IsCompactDivisor s) [Fintype ↥(divisorComponents s)]

/-- Keep the transversal arcs of the original support even when a
component disappears. Both factors may contain the same component. -/
theorem sum_weightOn_lt_of_factor {f : J.Hom K}
    (ha : {x | a.val x = 0} ⊆ {x | s.val x = 0}) (he : f.mapSections t = a)
    (hf : ∃ x, f.val x = 0) :
    ∑ j, D.weightOn j t < ∑ j, D.weightOn j a := by
  have hsub : {x | f.val x = 0} ⊆ {x | s.val x = 0} :=
    fun _ hx ↦ ha (zero_of_residual he hx)
  have hadd (j : ↥(divisorComponents s)) :
      D.weightOn j a = D.weightOn j f + D.weightOn j t := by
    have htop := D.order_ne_top_of_subset j ha
    rw [← he] at htop ⊢
    have h := orderAlong_mapSections_ne_top f t (D.transverse j).1 htop
    rw [weightOn,orderAlong_mapSections f t (D.transverse j).1,ENat.toNat_add h.1 h.2]
    rfl
  obtain ⟨C,hC,hfC⟩ := D.hypersurface.exists_component_subset (D.of_subset hsub).hypersurface
    hsub hf
  apply Finset.sum_lt_sum
  · intro j _
    rw [hadd]
    exact Nat.le_add_left _ _
  let j : ↥(divisorComponents s) := ⟨C,hC⟩
  exact ⟨j,Finset.mem_univ _,by
    rw [hadd]
    exact Nat.lt_add_of_pos_left ((D.weightOn_pos_iff j hsub).mpr hfC)⟩

end ComplexGeometry.LineCocycle.IsCompactDivisor
