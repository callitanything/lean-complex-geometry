module

import ComplexGeometry.Divisor.Component.FixedComponents
public import ComplexGeometry.Surface.Intersection.Curve.CurveIntersection

/-!
# An effective line has nonnegative degree on a nef cycle of smooth curves

It suffices to test the weighted cycle on its own components. Both the
components and the section are given on a possibly noncompact surface.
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
  (D : ∀ a, IsSmoothHypersurface ℂ E (range (i a))) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {ι : Type*} {L : LineCocycle E X ι} {s : L.sections}
  [PreconnectedSpace X]

include D in
theorem weighted_degreeOnCurve_nonneg (w : α → ℕ)
    (h : ∀ a, 0 ≤ ∑ b, (w b : ℤ) * (D a).intersectionWith (hi b)) (hs : s ≠ 0) :
    0 ≤ ∑ b, (w b : ℤ) * L.degreeOnCurve (hi b) := by
  obtain ⟨m,hm⟩ := exists_multiplicities_of_section hi D hs
  calc
    0 ≤ ∑ a, (m a : ℤ) * ∑ b, (w b : ℤ) * (D a).intersectionWith (hi b) :=
      Finset.sum_nonneg fun a _ ↦ mul_nonneg (Nat.cast_nonneg _) (h a)
    _ = ∑ b, (w b : ℤ) * ∑ a, (m a : ℤ) * (D a).intersectionWith (hi b) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ mul_left_comm _ _ _
    _ ≤ _ := Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hm b) (Nat.cast_nonneg _)

end LineCocycle

end ComplexGeometry
