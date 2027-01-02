module

import ComplexGeometry.Divisor.Arc.ArcComponentOrder
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisorWeight
import ComplexGeometry.AnalyticSet.Arc.ComponentArc
import ComplexGeometry.AnalyticSet.Hypersurface.ContainedHypersurface
import ComplexGeometry.Divisor.Arc.ArcOrderMap
import ComplexGeometry.Divisor.Arc.ArcOrderSum
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.Divisor.Residual.CancelSectionGerm
import ComplexGeometry.Divisor.Residual.ResidualValue
import ComplexGeometry.Surface.Normalization.Intersection

/-!
# Induction on the components of a compact divisor without ambient connectedness
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

universe u

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι : Type u} {κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}

namespace LineCocycle

namespace IsCompactDivisor

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (D : IsCompactDivisor s) (C : ↥(divisorComponents s))

theorem order_ne_top_of_subset (ht : {x | a.val x = 0} ⊆ {x | s.val x = 0}) :
    K.orderAlong a (D.arc C) ≠ ⊤ :=
  orderAlong_ne_top_of_eventually_ne_zero (D.transverse C).1
    ((D.transverse C).eventually_notMem.mono fun _ hx hz ↦ hx (ht hz))

open scoped Classical in
theorem order_remove (ht : {x | a.val x = 0} ⊆ {x | s.val x = 0})
    (j : ↥(divisorComponents s)) (f : (D.component j).reducedLine.Hom K)
    (hf : f.mapSections (D.component j).reducedSection = a) :
    (K.orderAlong a (D.arc C)).toNat =
      (((D.component j).reducedLine.homLine K).orderAlong f (D.arc C)).toNat +
        if C = j then 1 else 0 := by
  have hne := D.order_ne_top_of_subset C ht
  have ho := (D.component j).isReduced_reducedSection.orderAlong_component D.hypersurface
    j.property C.property (D.transverse C) (D.arc_mem C)
  have hnr : (D.component j).reducedLine.orderAlong (D.component j).reducedSection
      (D.arc C) ≠ ⊤ := by rw [ho]; split <;> simp
  rw [← hf] at hne ⊢
  rw [f.orderAlong_mapSections _ (D.transverse C).1,ENat.toNat_add
    (orderAlong_mapSections_ne_top _ _ (D.transverse C).1 hne).1 hnr,ho]
  by_cases h : C = j
  · simp [h]
  · have hn : C.val ≠ j.val := fun he ↦ h (Subtype.ext he)
    simp [h,hn]

/-- The induction motive permits changes of indexing set after each division.
Even the residual lines in the induction are only assumed nonzero on a dense set. -/
theorem induction
    (P : ∀ {μ : Type u} (J : LineCocycle E X μ), J.sections → Prop)
    (hunit : ∀ {μ : Type u} (J : LineCocycle E X μ) (t : J.sections),
      (∀ x, t.val x ≠ 0) → P J t)
    (hstep : ∀ {μ : Type u} (J : LineCocycle E X μ) (t : J.sections)
      (j : ↥(divisorComponents s)) (f : (D.component j).reducedLine.Hom J),
      Dense {x | t.val x ≠ 0} → {x | t.val x = 0} ⊆ {x | s.val x = 0} →
      f.mapSections (D.component j).reducedSection = t →
      P ((D.component j).reducedLine.homLine J) f → P J t) :
    P L s := by
  classical
  let := D.finite.fintype
  have claim (n : ℕ) : ∀ {μ : Type u} (J : LineCocycle E X μ) (t : J.sections),
      Dense {x | t.val x ≠ 0} → {x | t.val x = 0} ⊆ {x | s.val x = 0} →
      ∑ j, (J.orderAlong t (D.arc j)).toNat = n → P J t := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro μ J t hd ht hn
      by_cases hz : ∃ x, t.val x = 0
      · obtain ⟨T,hT,hs⟩ := D.hypersurface.exists_component_subset
          (isAnalyticHypersurface_of_dense_nonzero hd) ht hz
        let j : ↥(divisorComponents s) := ⟨T,hT⟩
        have hr := (D.component j).isReduced_reducedSection
        obtain ⟨f,hf⟩ := (hr.dividesSection_iff (t := t)).mpr fun _ hx ↦ hs hx
        apply hstep J t j f hd ht hf
        have hlt := sum_orderAlong_quotient_lt f (D.component j).reducedSection
          (fun i ↦ (D.transverse i).1) (fun i ↦ by rw [hf]; exact D.order_ne_top_of_subset i ht)
          (b := j) ((hr.eq_zero_iff _).mpr (D.arc_mem j))
        rw [hf,hn] at hlt
        exact ih _ hlt _ f (dense_nonzero_factors hf hd).2
          (fun _ hx ↦ ht (zero_of_residual hf hx)) rfl
      · exact hunit J t (not_exists.mp hz)
  exact claim _ L s D.dense (Subset.refl _) rfl

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
