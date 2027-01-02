module

public import ComplexGeometry.Surface.Elliptic.Vertical.VerticalExcess
import ComplexGeometry.Surface.Elliptic.Canonical.Square
public import ComplexGeometry.Surface.Elliptic.Basic
import ComplexGeometry.Surface.Elliptic.Canonical.PowerPullback

/-!
# The intersection term for a vertical field
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) [Nontrivial B]
  (S : Set B) [Fintype S] {ι : Type*} (R : LineCocycle ℂ B ι)

/-- Tensor the pulled-back line with the line of the excess.
A local map to the tangent bundle will be divided by the excess equation. -/
abbrev saturatedVerticalLine :=
  (R.pullback f.holomorphic).tensor (verticalExcessLine f.holomorphic f.surjective S)

theorem saturatedVerticalLine_pullback {κ : Type*} (A : LineCocycle ℂ B κ) :
    (A.pullback f.holomorphic).intersectionNumber f.dimension (f.saturatedVerticalLine S R) = 0 := by
  rw [saturatedVerticalLine,intersectionNumber_tensor_right,
    f.intersectionNumber_pullback_eq_zero,verticalExcess_intersection_pullback,add_zero]

theorem saturatedVerticalLine_canonical (hm : IsRelativelyMinimal E p) :
    (canonicalLine E X).intersectionNumber f.dimension (f.saturatedVerticalLine S R) = 0 := by
  obtain ⟨n,κ,A,hn,⟨e⟩⟩ := f.exists_canonical_power_pullback hm
  have he := f.saturatedVerticalLine_pullback S R A
  rw [e.intersectionNumber_left, intersectionNumber_power_left] at he
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hn.ne')

theorem saturatedVerticalLine_square :
    (f.saturatedVerticalLine S R).intersectionNumber f.dimension (f.saturatedVerticalLine S R) =
      (verticalExcessLine f.holomorphic f.surjective S).intersectionNumber f.dimension
        (verticalExcessLine f.holomorphic f.surjective S) := by
  rw [intersectionNumber_tensor_left, f.saturatedVerticalLine_pullback, zero_add,
    intersectionNumber_tensor_right, intersectionNumber_comm f.dimension _ (R.pullback _),
    verticalExcess_intersection_pullback, zero_add]

/-- The correction in the index inequality is the negative of a vertical
self-intersection. This uses the canonical bundle formula. -/
theorem vertical_pairing (hm : IsRelativelyMinimal E p) :
    (f.saturatedVerticalLine S R).intersectionNumber f.dimension
      ((f.saturatedVerticalLine S R).homLine ((canonicalLine E X).power (-1 : ℤ))) =
      -(verticalExcessLine f.holomorphic f.surjective S).intersectionNumber f.dimension
        (verticalExcessLine f.holomorphic f.surjective S) := by
  rw [intersectionNumber_homLine_right,intersectionNumber_power_right,
    intersectionNumber_comm f.dimension _ (canonicalLine E X),
    f.saturatedVerticalLine_canonical S R hm, mul_zero, zero_sub, f.saturatedVerticalLine_square]

end ComplexGeometry.IsEllipticFibration
