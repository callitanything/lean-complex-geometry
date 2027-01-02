module

import ComplexGeometry.Divisor.Component.NegativeRestriction
import ComplexGeometry.Divisor.Arc.ArcOrderSum
public import ComplexGeometry.Divisor.Arc.ArcOrder
public import ComplexGeometry.Surface.Intersection.Curve.CurveIntersection
import ComplexGeometry.Divisor.Arc.FiniteArc

/-!
# Removing fixed components from an effective line

Given finitely many smooth curves in a surface, divide out one component
at a time whenever the degree of the remaining line there is negative.
A finite order on one test disc for each curve suffices for termination.
No compactness of the ambient surface is needed.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] {α : Type*} [Fintype α] {B : α → Type}
  [∀ a, TopologicalSpace (B a)] [∀ a, ChartedSpace ℂ (B a)]
  [∀ a, IsManifold 𝓘(ℂ) ∞ (B a)] [∀ a, T2Space (B a)]
  [∀ a, CompactSpace (B a)] [∀ a, ConnectedSpace (B a)]
  {i : ∀ a, B a → X} (hi : ∀ a, ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ (i a))
  (D : ∀ a, IsSmoothHypersurface ℂ E (range (i a)))
  {ι : Type*} {L : LineCocycle E X ι} {s : L.sections}

theorem exists_multiplicities_of_finite_orders
    {c : α → ℂ → X} (hc : ∀ a, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ (c a) 0)
    (h0 : ∀ a, c a 0 ∈ range (i a)) (hs : ∀ a, L.orderAlong s (c a) ≠ ⊤) :
    ∃ m : α → ℕ, ∀ b, ∑ a, (m a : ℤ) * (D a).intersectionWith (hi b) ≤
      L.degreeOnCurve (hi b) := by
  classical
  generalize hn : (∑ a, (L.orderAlong s (c a)).toNat) = n
  induction n using Nat.strong_induction_on generalizing ι with
  | ind n ih =>
    by_cases h : ∀ b, 0 ≤ L.degreeOnCurve (hi b)
    · exact ⟨fun _ ↦ 0,fun b ↦ by simpa using h b⟩
    push Not at h
    obtain ⟨b,hb⟩ := h
    obtain ⟨u,hu⟩ := ((D b).isDefiningSection).dividesSection_of_degreeOnCurve_neg
      (hi b) s hb
    subst s
    have ht := sum_orderAlong_quotient_lt u _ hc hs
      ((D b).canonicalSection_zero_iff _ |>.mpr (h0 b))
    rw [hn] at ht
    obtain ⟨m,hm⟩ := ih _ ht (fun a ↦ (orderAlong_mapSections_ne_top u _ (hc a) (hs a)).1) rfl
    refine ⟨fun a ↦ m a + if a = b then 1 else 0, fun d ↦ ?_⟩
    have hmd := hm d
    rw [degreeOnCurve_homLine] at hmd
    simp only [Nat.cast_add,add_mul,Finset.sum_add_distrib]
    simpa [IsSmoothHypersurface.intersectionWith,ite_mul] using
      (le_sub_iff_add_le.mp hmd)

theorem exists_multiplicities_of_section [PreconnectedSpace X] (hs : s ≠ 0) :
    ∃ m : α → ℕ, ∀ b, ∑ a, (m a : ℤ) * (D a).intersectionWith (hi b) ≤
      L.degreeOnCurve (hi b) := by
  have h (a : α) : ∃ c : ℂ → X, c 0 ∈ range (i a) ∧
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ c 0 ∧ L.orderAlong s c ≠ ⊤ := by
    obtain ⟨p⟩ := (inferInstance : Nonempty (B a))
    obtain ⟨c,h0,hc,ht⟩ := exists_orderAlong_ne_top hs (i a p)
    exact ⟨c,⟨p,h0.symm⟩,hc,ht⟩
  choose c h0 hc ht using h
  exact exists_multiplicities_of_finite_orders hi D hc h0 ht

end LineCocycle

end ComplexGeometry
