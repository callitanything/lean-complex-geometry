module

import ComplexGeometry.LineBundle.Growth.PencilBound
import ComplexGeometry.Surface.AlgebraicDimension.CommonPencil
import ComplexGeometry.Surface.AlgebraicDimension.PencilBasePoints
public import ComplexGeometry.LineBundle.Meromorphic.MeromorphicQuotient
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Algebra.Polynomial.IndependentGenerators
import ComplexGeometry.LineBundle.Growth.MeromorphicBound
import ComplexGeometry.LineBundle.Meromorphic.IndependentRatios
import ComplexGeometry.Manifold.Meromorphic.Field
import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection
import ComplexGeometry.Divisor.Jet.QuotientValue
import ComplexGeometry.LineBundle.Growth.Characterization

/-!
# Detecting algebraic dimension two by finite nonempty base loci
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {s t : L.sections}
variable (d : finrank ℂ E = 2)

include d

theorem positive_square_of_two_ratios {κ : Type*} {A : LineCocycle E M κ}
    {t v : A.sections} (ht : Dense {x | t.val x ≠ 0}) (hv : (commonZeros t v).Finite)
    (s : Fin 2 → A.sections) {f : Fin 2 → meromorphicFunctions E M}
    (hs : ∀ i, meromorphicQuotient (s i) t ht = f i) (hf : AlgebraicIndependent ℂ f) :
    (commonZeros t v).Nonempty ∧ 0 < A.intersectionNumber d A ∧
      ∀ n : ℕ, (n + 1) ^ 2 ≤ finrank ℂ (A.power (2 * n : ℕ)).sections := by
  let w : Fin (2 + 1) → A.sections := Fin.cons t s
  have hw : Dense {x | (w 0).val x ≠ 0} := by simpa [w] using ht
  have he : (fun i : Fin 2 ↦ meromorphicQuotient (w i.succ) (w 0) hw) = f := by
    funext i
    simpa [w] using hs i
  have hl (n : ℕ) : (n + 1) ^ 2 ≤ finrank ℂ (A.power (2 * n : ℕ)).sections :=
    finrank_power_lower_of_independent_ratios w hw (he.symm ▸ hf) n _ le_rfl
  have hn : (commonZeros t v).Nonempty := exists_common_zero_of_quadratic_growth ht hl v
  refine ⟨hn, ?_, hl⟩
  exact lt_of_le_of_ne (intersectionNumber_nonneg d ht hv)
    (Ne.symm ((intersectionNumber_eq_zero_iff d ht hv).not.mpr hn.ne_empty))

variable [ConnectedSpace M]

/-- The line presenting the independent pair has at least quadratic growth.
Its chosen denominator belongs to a pencil with positive self-intersection. -/
theorem exists_positive_pencil (ha : algebraicDimension E M = 2) :
    ∃ (A : LineCocycle E M (Fin 2 → M)) (t v : A.sections),
      Dense {x | t.val x ≠ 0} ∧ (commonZeros t v).Finite ∧
      (commonZeros t v).Nonempty ∧ 0 < A.intersectionNumber d A ∧
      ∀ n : ℕ, (n + 1) ^ 2 ≤ finrank ℂ (A.power (2 * n : ℕ)).sections := by
  have h2 : ((2 : ℕ) : Cardinal) ≤ algebraicDimension E M := by simp [ha]
  obtain ⟨f, _, hf⟩ := exists_algebraicIndependent_in_generators
    (Algebra.adjoin_univ ℂ (meromorphicFunctions E M)) h2
  obtain ⟨A, t, ht, s, v, hs, hv⟩ := exists_common_denominator_finite d f
  exact ⟨A, t, v, ht, hv, positive_square_of_two_ratios d ht hv s hs hf⟩

theorem algebraicDimension_eq_two_of_finite_base {ι : Type*} {A : LineCocycle E M ι}
    {s t : A.sections} (hs : Dense {x | s.val x ≠ 0})
    (hf : (commonZeros s t).Finite) (hn : (commonZeros s t).Nonempty) :
    algebraicDimension E M = 2 := by
  have hb : algebraicDimension E M ≤ 2 := by simpa [d] using algebraicDimension_le_finrank E M
  rcases hb.eq_or_lt with he | he
  · exact he
  have h1 : algebraicDimension E M ≤ 1 := by
    simpa using (Cardinal.lt_natCast_add_one_iff (n := 1)).mp
      (by simpa only [Nat.cast_one, one_add_one_eq_two] using he)
  have hne : s ≠ 0 := by
    obtain ⟨x, hx⟩ := hs.nonempty
    intro hz
    exact hx (by rw [hz]; rfl)
  have hz := intersectionNumber_eq_zero_of_pencil d h1 hne hf A
  exact (hn.ne_empty ((intersectionNumber_eq_zero_iff d hs hf).mp hz)).elim

theorem algebraicDimension_eq_two_iff_pencil :
    algebraicDimension E M = 2 ↔
      ∃ (A : LineCocycle E M (Fin 2 → M)) (s t : A.sections),
        Dense {x | s.val x ≠ 0} ∧ (commonZeros s t).Finite ∧ (commonZeros s t).Nonempty := by
  refine ⟨fun ha ↦ ?_, fun ⟨_, _, _, h, hf, hn⟩ ↦
    algebraicDimension_eq_two_of_finite_base d h hf hn⟩
  obtain ⟨A, s, t, h, hf, hn, _⟩ := exists_positive_pencil d ha
  exact ⟨A, s, t, h, hf, hn⟩

end ComplexGeometry.LineCocycle
