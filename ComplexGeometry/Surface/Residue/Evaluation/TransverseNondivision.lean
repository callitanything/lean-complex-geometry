module

import ComplexGeometry.Surface.Residue.Horizontal.ComponentAvoidance
public import ComplexGeometry.AnalyticSet.Arc.TransverseArc
public import ComplexGeometry.Divisor.Arc.ArcOrder
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
import ComplexGeometry.AnalyticSet.Arc.ComponentArc
import ComplexGeometry.Divisor.Arc.ArcOrderMap
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.Divisor.Residual.CancelSourceHom
import ComplexGeometry.LineBundle.Morphism.DivisibilityOn
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Divisor.Cohomology.CompactComponentInduction

/-!
# Detecting failure of divisibility on every transverse arc through one point
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

universe u v

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  {ι : Type u} {κ : Type v} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections}

namespace LineCocycle.IsCompactDivisor

variable (D : IsCompactDivisor s) (d : Module.finrank ℂ E = 2)
  {Z : Set X} (hf : (Z ∩ {x | s.val x = 0}).Finite)

include D d hf in
/-- The tested section may have further zeros off the divisor.
The finite set to avoid may be prescribed before choosing the point. -/
theorem exists_transverse_order_lt (hn : ¬ DividesSection s t) :
    ∃ x ∈ hypersurfaceRegularLocus E {y | s.val y = 0}, x ∉ Z ∧
      ∀ c : ℂ → X, c 0 = x → IsTransverseArc E {y | s.val y = 0} c →
        K.orderAlong t c < L.orderAlong s c := by
  let S := {x | s.val x = 0}
  let P : ∀ {μ : Type u} (J : LineCocycle E X μ), J.sections → Prop := fun J r ↦
    ∀ {ν : Type v} {N : LineCocycle E X ν} (a : N.sections), ¬ DividesSection r a →
      ∃ x ∈ hypersurfaceRegularLocus E S, x ∉ Z ∧
        ∀ c : ℂ → X, c 0 = x → IsTransverseArc E S c → N.orderAlong a c < J.orderAlong r c
  have h : P L s := by
    refine D.induction P ?_ ?_
    · intro μ J r hu ν N a hn'
      exact (hn' (dividesSection_of_nowhere_zero hu a)).elim
    · intro μ J r i f _ _ he ih ν N a hn'
      let u := (D.component i).reducedSection
      have hu := (D.component i).isReduced_reducedSection
      by_cases ha : DividesSection u a
      · obtain ⟨g,hg⟩ := ha
        obtain ⟨x,hx,hz,ht⟩ := ih g (fun hh ↦ hn' (by
          rw [← he,← hg]; exact hh.mapSections u))
        refine ⟨x,hx,hz,fun c hc htr ↦ ?_⟩
        have hfin : (D.component i).reducedLine.orderAlong u c ≠ ⊤ := by
          apply orderAlong_ne_top_of_eventually_ne_zero htr.1
          exact htr.eventually_notMem.mono fun z hz hzero ↦
            hz (i.property.1.2 ((hu.eq_zero_iff _).mp hzero))
        rw [← he,← hg,g.orderAlong_mapSections _ htr.1,f.orderAlong_mapSections _ htr.1]
        exact (ENat.add_lt_add_iff_right hfin).mpr (ht c hc htr)
      · have hne : (i.val ∩ {y | a.val y ≠ 0}).Nonempty := by
          by_contra h0
          apply ha
          exact hu.dividesSection_iff.mpr fun y hy ↦ by_contra fun h ↦ h0 ⟨y,hy,h⟩
        obtain ⟨x,hx,hw,hr,hz⟩ := D.hypersurface.exists_regular_component_of_open d
          D.compact i.property hf (isOpen_nonzero a) hne
        refine ⟨x,hr,hz,fun c hc htr ↦ ?_⟩
        have hv : r.val (c 0) = 0 := by
          rw [hc,← he,Hom.mapSections_apply,(hu.eq_zero_iff _).mpr hx,mul_zero]
        rw [(orderAlong_eq_zero htr.1).mpr (show a.val (c 0) ≠ 0 by rw [hc]; exact hw)]
        exact pos_of_ne_zero fun h0 ↦ (orderAlong_eq_zero htr.1).mp h0 hv
  exact h t hn

end LineCocycle.IsCompactDivisor

end ComplexGeometry
