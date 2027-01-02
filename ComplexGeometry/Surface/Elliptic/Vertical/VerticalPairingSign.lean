module

public import ComplexGeometry.Surface.Elliptic.Vertical.VerticalPairing
import ComplexGeometry.LineBundle.Euler.EulerOperations

/-!
# Sign and equality in the vertical intersection term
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
  (S : Set B) [Fintype S] {ι : Type*} (R : LineCocycle ℂ B ι) (hm : IsRelativelyMinimal E p)

include hm

theorem vertical_pairing_nonneg :
    0 ≤ (f.saturatedVerticalLine S R).intersectionNumber f.dimension
      ((f.saturatedVerticalLine S R).homLine ((canonicalLine E X).power (-1 : ℤ))) := by
  rw [f.vertical_pairing S R hm, neg_nonneg, verticalExcess_square]
  exact Finset.sum_nonpos fun b _ ↦ fiberExcess_square_nonpos
    f.holomorphic f.surjective b.val f.dimension

/-- No multiple fiber is excluded. Vanishing means that the primitive
equation has multiplicity one on each component over the chosen values. -/
theorem vertical_pairing_eq_zero_iff :
    (f.saturatedVerticalLine S R).intersectionNumber f.dimension
      ((f.saturatedVerticalLine S R).homLine ((canonicalLine E X).power (-1 : ℤ))) = 0 ↔
      ∀ x, (verticalExcessSection f.holomorphic f.surjective S).val x ≠ 0 := by
  rw [f.vertical_pairing S R hm, neg_eq_zero]
  constructor
  · intro h x
    rw [verticalExcess_square] at h
    have he := (Finset.sum_eq_zero_iff_of_nonpos
      (fun (b : S) _ ↦ fiberExcess_square_nonpos
        f.holomorphic f.surjective b.val f.dimension)).mp h
    rw [verticalExcessSection_apply]
    exact Finset.prod_ne_zero_iff.mpr fun b hb ↦
      fiberExcessSection_ne_zero_of_square_eq_zero f.holomorphic f.surjective b.val
        f.dimension (f.connected b.val) (he b hb) x
  · intro h
    have ht : (verticalExcessLine f.holomorphic f.surjective S).IsTrivial :=
      ⟨verticalExcessSection f.holomorphic f.surjective S,h⟩
    rw [intersectionNumber, ht.eulerClass_eq_zero, map_zero]

end ComplexGeometry.IsEllipticFibration
