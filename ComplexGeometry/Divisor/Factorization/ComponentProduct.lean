module

import ComplexGeometry.Divisor.Multiplicity.ComponentMultiplicity
import ComplexGeometry.Divisor.Component.ComponentWeights
import ComplexGeometry.Divisor.Component.SupportDivision
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.LineBundle.Picard.Basic

/-!
# The Picard class of a section supported on a finite union of components
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E : Type*} {M ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {Z : Set M} (hZ : IsAnalyticHypersurface E Z)
  {L : LineCocycle E M ι} {s : L.sections}
  (hsZ : ∀ x, s.val x = 0 → x ∈ Z)
  (c : ↥(analyticComponents E Z) → ℂ → M)
  (hc : ∀ i, IsTransverseArc E Z (c i)) (hx : ∀ i, c i 0 ∈ i.val)
  [Fintype ↥(analyticComponents E Z)] [PreconnectedSpace M]

include hZ hsZ hc hx

/-- Induct by removing one reduced component at a time. The motive allows
different index types, since division produces a section of a Hom bundle. -/
theorem induction_on_components
    (A : ↥(analyticComponents E Z) → LineCocycle E M M)
    (v : ∀ i, (A i).sections)
    (hv : ∀ i, (A i).IsReducedSection (v i) i.val)
    (P : ∀ {κ : Type} (K : LineCocycle E M κ), K.sections → Prop)
    (hunit : ∀ {κ : Type} (K : LineCocycle E M κ) (u : K.sections),
      (∀ x, u.val x ≠ 0) → P K u)
    (hstep : ∀ {κ : Type} (K : LineCocycle E M κ) (u : K.sections)
      (j : ↥(analyticComponents E Z)) (a : (A j).Hom K),
      (∀ x, u.val x = 0 → x ∈ Z) → a.mapSections (v j) = u →
      P ((A j).homLine K) a → P K u)
    (hs : s ≠ 0) : P L s := by
  classical
  have claim : ∀ n : ℕ, ∀ {κ : Type} (K : LineCocycle E M κ) (t : K.sections),
      (∀ x, t.val x = 0 → x ∈ Z) → t ≠ 0 →
      (∑ i, (K.orderAlong t (c i)).toNat) = n → P K t := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro κ K t htZ ht hsum
      by_cases hz : ∃ x, t.val x = 0
      · obtain ⟨j, a, ha, ha0, haZ⟩ := exists_component_factor hZ A v hv ht htZ hz
        have hw (i : ↥(analyticComponents E Z)) : (K.orderAlong t (c i)).toNat =
            (((A j).homLine K).orderAlong a (c i)).toNat + if i = j then 1 else 0 :=
          orderAlong_remove_component hZ htZ c hc hx (hv j) a ha i
        have hsum' := PicardGroup.sum_component_weights hw
        have hlt : (∑ i, (((A j).homLine K).orderAlong a (c i)).toNat) < n := by omega
        exact hstep K t j a htZ ha (ih _ hlt ((A j).homLine K) a haZ ha0 rfl)
      · exact hunit K t (by simpa using hz)
  exact claim (∑ i, (L.orderAlong s (c i)).toNat) L s hsZ hs rfl

/-- The order is read on one transverse arc through each component of the
chosen hypersurface. Components disjoint from the zeros contribute zero. -/
theorem picardClass_eq_prod_orderAlong
    (A : ↥(analyticComponents E Z) → LineCocycle E M M)
    (v : ∀ i, (A i).sections)
    (hv : ∀ i, (A i).IsReducedSection (v i) i.val)
    (hs : s ≠ 0) :
    L.picardClass = ∏ i, (A i).picardClass ^ (L.orderAlong s (c i)).toNat := by
  classical
  refine induction_on_components hZ hsZ c hc hx A v hv
    (fun K t ↦ K.picardClass = ∏ i, (A i).picardClass ^ (K.orderAlong t (c i)).toNat)
    ?_ ?_ hs
  · intro κ K t hn
    rw [(picardClass_eq_one_iff K).mpr ⟨t, hn⟩]
    apply (Finset.prod_eq_one ?_).symm
    intro i hi
    rw [(orderAlong_eq_zero (hc i).1).mpr (hn (c i 0))]
    simp
  · intro κ K t j a htZ ha hrec
    have hw (i : ↥(analyticComponents E Z)) : (K.orderAlong t (c i)).toNat =
        (((A j).homLine K).orderAlong a (c i)).toNat + if i = j then 1 else 0 :=
      orderAlong_remove_component hZ htZ c hc hx (hv j) a ha i
    have hprod := PicardGroup.prod_component_weights hw (fun i ↦ (A i).picardClass)
    calc
      K.picardClass = ((A j).homLine K).picardClass * (A j).picardClass := by
        simp [homLine, picardClass_tensor, picardClass_dual, mul_comm]
      _ = ∏ i, (A i).picardClass ^ (K.orderAlong t (c i)).toNat := by
        rw [hrec, ← hprod]

end LineCocycle

end ComplexGeometry
