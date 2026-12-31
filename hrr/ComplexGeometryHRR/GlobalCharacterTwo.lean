module

public import ComplexGeometryHRR.CharacterLow

@[expose] public section

/-! The second component of the original rank-two Chern character. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory
variable {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
  (h : ContinuousHermitianMetric E) (hr : ∀ x, Module.finrank ℂ (E x) = 2)

include hr in
/-- The degree-four Chern character is the normalized second Newton polynomial. -/
theorem global_character_two :
    globalChernCharacterComponent E h 2 = (1 / 2 : ℚ) •
      (singularCohomologyEvenCup ℚ X 1 1 (rationalChern E h 1) (rationalChern E h 1) -
        (2 : ℕ) • rationalChern E h 2) := by
  apply singularEvenCohomologyOf_injective ℚ X 2
  have h₂ := two_mul_evenCharacter_two E h 2 hr
  have hc : singularEvenCohomologyOf ℚ X 2
      (singularCohomologyEvenCup ℚ X 1 1 (rationalChern E h 1) (rationalChern E h 1)) =
        evenChern E h 1 ^ 2 :=
    (singularEvenCohomologyOf_cup ℚ X 1 1 _ _).trans (pow_two _).symm
  have hs : (2 : ℕ) • singularEvenCohomologyOf ℚ X 2 (rationalChern E h 2) =
      2 * evenChern E h 2 := by rw [nsmul_eq_mul, Nat.cast_ofNat]; rfl
  rw [map_smul, map_sub, map_nsmul, hc, hs, ← h₂,
    ← Nat.cast_ofNat (R := SingularEvenCohomology ℚ X), ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  norm_num
  rfl

end IndexInterop
