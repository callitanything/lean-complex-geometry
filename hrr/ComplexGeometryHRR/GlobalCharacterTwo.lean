module

public import ComplexGeometryHRR.NewtonTwoCohomology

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
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 800000 in
/-- The degree-four Chern character is the normalized second Newton polynomial. -/
theorem global_character_two :
    globalChernCharacterComponent E h 2 = (1 / 2 : ℚ) •
      (singularCohomologyEvenCup ℚ X 1 1 (rationalChern E h 1) (rationalChern E h 1) -
        (2 : ℕ) • rationalChern E h 2) := by
  let f : C(X, X) := ContinuousMap.id X
  let e : AtiyahSinger.ComplexBundle.Iso E ((f : X → X) *ᵖ E) := (pullbackIdIso (E := E)).symm
  have hc := globalChernCharacterComponent_pullback_eq_chernCharacterComponent E h f E h 2 hr e 2
  have h₁ := globalChernClass_pullback_eq_chernClass E h f E h 2 hr e 1
  have h₂ := globalChernClass_pullback_eq_chernClass E h f E h 2 hr e 2
  have hidQ (k : ℕ) : singularCohomologyPullback ℚ f k = 𝟙 (singularCohomology ℚ X k) :=
    (singularCohomologyFunctor ℚ k).map_id _
  have hidZ (k : ℕ) : singularCohomologyPullback ℤ f k = 𝟙 (singularCohomology ℤ X k) :=
    (singularCohomologyFunctor ℤ k).map_id _
  rw [hidQ, ModuleCat.id_apply] at hc
  rw [hidZ, ModuleCat.id_apply] at h₁ h₂
  let := h.fiberNormedAddCommGroup
  let := h.fiberInnerProductSpace
  let := nativeModelTopology E (EuclideanSpace ℂ (Fin 2))
  let := h.nativeFiberBundle 2 hr
  let := h.nativeVectorBundle 2 hr
  rw [chernCharacterComponent_eq_newton, newton_two_cohomology] at hc
  rw [← h₁, ← h₂] at hc
  norm_num [Nat.factorial, rationalChern] at hc ⊢
  exact hc

end IndexInterop
