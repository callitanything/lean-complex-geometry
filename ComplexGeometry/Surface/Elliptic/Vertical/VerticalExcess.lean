module

public import ComplexGeometry.Surface.Elliptic.Vertical.FiberExcess
import ComplexGeometry.Surface.Intersection.Pairing.WeightedTensor
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Divisor.Degree.CompactProperIntersection
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection

/-!
# Summing excess divisors over a finite set of values
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p) (S : Set B) [Fintype S]

abbrev verticalExcessLine : LineCocycle E X
    (∀ b : S, ↥(divisorComponents (fiberDivisorSection hp b.val)) → X) :=
  weightedTensor (fun b : S ↦ fiberExcessLine hp hs b.val) (fun _ ↦ 1)

abbrev verticalExcessSection : (verticalExcessLine hp hs S).sections :=
  weightedSection (fun b : S ↦ fiberExcessLine hp hs b.val)
    (fun b ↦ fiberExcessSection hp hs b.val) (fun _ ↦ 1)

omit [T2Space X] in
theorem verticalExcessSection_apply (x : X) :
    (verticalExcessSection hp hs S).val x = ∏ b : S, (fiberExcessSection hp hs b.val).val x := by
  simp only [verticalExcessSection,weightedSection_apply,pow_one]

omit [T2Space X] in
theorem verticalExcessSection_ne_zero {x : X} (hx : p x ∉ S) :
    (verticalExcessSection hp hs S).val x ≠ 0 := by
  rw [verticalExcessSection_apply]
  exact Finset.prod_ne_zero_iff.mpr fun b _ h ↦ hx
    ((fiberExcessSection_support hp hs b.val x h).symm ▸ b.property)

variable (d : finrank ℂ E = 2)

theorem fiberExcess_intersection_of_ne {b c : B} (h : b ≠ c) :
    (fiberExcessLine hp hs b).intersectionNumber d (fiberExcessLine hp hs c) = 0 := by
  have he : commonZeros (fiberExcessSection hp hs c) (fiberExcessSection hp hs b) = ∅ := by
    exact Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ h
      ((fiberExcessSection_support hp hs b x hx.2).symm.trans
        (fiberExcessSection_support hp hs c x hx.1))
  let H := compact_fiberExcessSection hp hs c
  rw [← H.degree_eq_intersectionNumber]
  exact (H.degree_eq_zero_iff d (he ▸ finite_empty)).mpr he

theorem verticalExcess_intersection_pullback {κ : Type*} (A : LineCocycle ℂ B κ) :
    (A.pullback hp).intersectionNumber d (verticalExcessLine hp hs S) = 0 := by
  rw [verticalExcessLine,intersectionNumber_weightedTensor_right]
  apply Finset.sum_eq_zero
  intro b _
  have he := (compact_fiberExcessSection hp hs b.val).degree_pullback_of_constant
    hp b.val A d (fiberExcessSection_support hp hs b.val)
  rw [IsCompactDivisor.degree_eq_intersectionNumber] at he
  rw [he,mul_zero]

theorem verticalExcess_square :
    (verticalExcessLine hp hs S).intersectionNumber d (verticalExcessLine hp hs S) =
      ∑ b : S, (fiberExcessLine hp hs b.val).intersectionNumber d (fiberExcessLine hp hs b.val) := by
  classical
  rw [verticalExcessLine,intersectionNumber_weightedTensor_left]
  apply Finset.sum_congr rfl
  intro b _
  rw [Nat.cast_one, one_mul, intersectionNumber_weightedTensor_right, Finset.sum_eq_single b]
  · simp only [Nat.cast_one,one_mul]
  · intro c _ hc
    rw [fiberExcess_intersection_of_ne hp hs d (fun h ↦ hc (Subtype.ext h.symm)),mul_zero]
  · simp

end ComplexGeometry
