module

import ComplexGeometry.Surface.Intersection.MemberEstimate
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.Intersection.NonnegativeSystems

/-!
# Uniform bounds for sections of line bundles of bounded degree
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

universe u

variable {E M ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] (d : finrank ℂ E = 2)
  {s u : L.sections} (hs : s ≠ 0) (hf : (commonZeros s u).Finite)
  (hp : 0 < L.intersectionNumber d L)

include hs hf hp

/-- The index type of the moving system is small. The lines being
estimated can have presentations in an arbitrary fixed universe. -/
theorem finrank_bound_of_intersection_lt (n : ℕ) :
    ∀ {κ : Type u} (K : LineCocycle E M κ), L.intersectionNumber d K < n →
      finrank ℂ K.sections ≤ n * (n + finrank ℂ ((L.power (-1)).cohomology 1)) := by
  induction n with
  | zero =>
    intro κ K hK
    rw [Nat.cast_zero] at hK
    exact ((isNefOnCurves_of_pencil d hf).finrank_zero_of_neg hK).le.trans (Nat.zero_le _)
  | succ n ih =>
    intro κ K hK
    by_cases ht : finrank ℂ K.sections = 0
    · exact ht.le.trans (Nat.zero_le _)
    have := nontrivial_of_finrank_pos (Nat.pos_of_ne_zero ht)
    obtain ⟨t, ht'⟩ := exists_ne (0 : K.sections)
    have h := finrank_le_subtract_member d hs hf ht'
    have h' := ih (L.homLine K) (by rw [intersectionNumber_homLine_right]; omega)
    rw [Nat.succ_mul, Nat.succ_add, Nat.mul_succ]
    omega

theorem exists_finrank_bound_of_intersection_le (N : ℤ) :
    ∃ C : ℕ, ∀ {κ : Type u} (K : LineCocycle E M κ),
      L.intersectionNumber d K ≤ N → finrank ℂ K.sections ≤ C :=
  ⟨_, fun {_} K hK ↦ finrank_bound_of_intersection_lt d hs hf hp (N.toNat + 1) K (by omega)⟩

end ComplexGeometry.LineCocycle
