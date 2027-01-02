module

import ComplexGeometry.Surface.AlgebraicDimension.BigDivisor
import ComplexGeometry.Surface.AlgebraicDimension.PositivePencil
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.AlgebraicDimension.DimensionBounds

/-!
# A positive effective divisor detects maximal algebraic dimension on a surface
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
variable [ConnectedSpace M] (d : finrank ℂ E = 2)

theorem algebraicDimension_eq_two_of_effective (hs : Dense {x | s.val x ≠ 0})
    (hp : 0 < L.intersectionNumber d L) : algebraicDimension E M = 2 := by
  have S : IsCompactComplexSurface E M :=
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, d⟩
  apply S.algebraicDimension_eq_two_of_quadratic L (a := 1) (b := 0) (c := 4) (d := 1)
    (by decide)
  apply Filter.Eventually.frequently
  filter_upwards [eventually_quadratic_twist d (trivial E M) hs hp] with n hn
  rw [(L.power n).trivialTensor.finrank_eq] at hn
  rw [one_mul, one_mul, Nat.cast_ofNat]
  nlinarith [Int.natCast_nonneg n]

include d in
theorem algebraicDimension_eq_two_iff_effective :
    algebraicDimension E M = 2 ↔
      ∃ (A : LineCocycle E M (Fin 2 → M)) (u : A.sections),
        u ≠ 0 ∧ 0 < A.intersectionNumber d A := by
  constructor
  · intro ha
    obtain ⟨A, u, _, hu, _, _, hp, _⟩ := exists_positive_pencil d ha
    refine ⟨A, u, ?_, hp⟩
    obtain ⟨x, hx⟩ := hu.nonempty
    intro he
    exact hx (by rw [he]; rfl)
  · rintro ⟨A, u, hu, hp⟩
    exact algebraicDimension_eq_two_of_effective d (A.dense_nonzero hu) hp

/-- A single positive effective line supplies a denominator for every twist. -/
theorem exists_effective_twist_of_algebraicDimension_two (ha : algebraicDimension E M = 2) :
    ∃ (A : LineCocycle E M (Fin 2 → M)) (u : A.sections),
      Dense {x | u.val x ≠ 0} ∧ 0 < A.intersectionNumber d A ∧
      ∀ {κ : Type*} (B : LineCocycle E M κ), ∀ᶠ n : ℕ in atTop,
        ∃ v : (B.tensor (A.power n)).sections, v ≠ 0 := by
  obtain ⟨A, u, _, hu, _, _, hp, _⟩ := exists_positive_pencil d ha
  exact ⟨A, u, hu, hp, fun B ↦ eventually_nonzero_twist d B hu hp⟩

end ComplexGeometry.LineCocycle
