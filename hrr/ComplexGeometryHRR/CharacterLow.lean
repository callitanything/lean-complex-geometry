module

public import ComplexGeometryHRR.GlobalFirst
public import ComplexGeometryHRR.PowerSums
public import ComplexGeometryHRR.ThreefoldTodd
public import AtiyahSinger.Topology.EvenCohomologyNaturality

@[expose] public section

/-!
# The Chern character of weight two and three

For a complex vector bundle of constant rank, `2 ch₂ = c₁² - 2c₂` and
`6 ch₃ = c₁³ - 3c₁c₂ + 3c₃`. The rank is arbitrary. The proof pulls the classes back to the
flag bundle, where they are symmetric functions of the Chern roots.
-/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory

section Roots

variable (r : ℕ) {X : Type} [TopologicalSpace X]
  (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  (h : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    ContinuousHermitianMetric E)

attribute [local instance] hermitianFlagTopology

/-- The Chern roots on the flag bundle, in the ring of even cohomology. -/
def evenRoot (i : Fin r) : SingularEvenCohomology ℚ (HermitianFlagBundle r E h) :=
  singularEvenCohomologyOf ℚ _ 1 (singularCohomologyRationalization (HermitianFlagBundle r E h) 2
    (flagChernRoot r E h i))

/-- The rational Chern class of weight `k`, in degree `2k`, of a bundle with a fixed model
fiber. -/
def evenModelChern (k : ℕ) : SingularEvenCohomology ℚ X :=
  singularEvenCohomologyOf ℚ X k
    (singularCohomologyRationalization X (2 * k) (chernClass r E h k))

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
theorem pullback_evenChern (k : ℕ) :
    singularEvenCohomologyPullback ℚ (hermitianFlagProjection r E h) (evenModelChern r E h k) =
      (Finset.univ.val.map (evenRoot r E h)).esymm k := by
  rw [evenModelChern, singularEvenCohomologyPullback_of,
    ← singularCohomologyRationalization_naturality,
    chernClass_flag_pullback, singularCohomologyRationalization_elementarySymmetric,
    singularEvenCohomologyOf_elementarySymmetric, List.map_ofFn, ← Fin.univ_val_map,
    Multiset.map_map]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
theorem pullback_evenCharacter (k : ℕ) :
    singularEvenCohomologyPullback ℚ (hermitianFlagProjection r E h)
      (singularEvenCohomologyOf ℚ X k (chernCharacterComponent r E h k)) =
      (Nat.factorial k : ℚ)⁻¹ • ∑ i, evenRoot r E h i ^ k := by
  rw [singularEvenCohomologyPullback_of, chernCharacterComponent_flag_pullback, map_smul, map_sum]
  simp_rw [singularEvenCohomologyOf_degreeTwoPow]
  rfl

/-- Pullback to the flag bundle is injective on the ring of even cohomology. -/
theorem flagPullback_injective : Function.Injective
    (singularEvenCohomologyPullback ℚ (hermitianFlagProjection r E h)) := by
  intro a b hab
  refine DirectSum.ext_component ℚ fun k ↦ ?_
  apply hermitianFlagProjection_cohomology_injective ℚ r E h (2 * k)
  have hk := congrArg (singularEvenCohomologyComponent ℚ _ k) hab
  rw [singularEvenCohomologyComponent_pullback, singularEvenCohomologyComponent_pullback] at hk
  exact hk

theorem two_mul_character_two :
    2 * singularEvenCohomologyOf ℚ X 2 (chernCharacterComponent r E h 2) =
      evenModelChern r E h 1 ^ 2 - 2 * evenModelChern r E h 2 := by
  apply flagPullback_injective r E h
  rw [map_sub, map_mul, map_mul, map_pow, map_ofNat, pullback_evenChern, pullback_evenChern,
    pullback_evenCharacter, ← sum_sq_eq]
  exact two_mul_inv_factorial_smul _

theorem six_mul_character_three :
    6 * singularEvenCohomologyOf ℚ X 3 (chernCharacterComponent r E h 3) =
      evenModelChern r E h 1 ^ 3 - 3 * evenModelChern r E h 1 * evenModelChern r E h 2 +
        3 * evenModelChern r E h 3 := by
  apply flagPullback_injective r E h
  rw [map_add, map_sub, map_mul, map_mul, map_mul, map_mul, map_pow, map_ofNat, map_ofNat,
    pullback_evenChern, pullback_evenChern, pullback_evenChern, pullback_evenCharacter,
    ← sum_cube_eq]
  exact six_mul_inv_factorial_smul _

/-- Chern classes above the rank vanish. -/
theorem evenModelChern_eq_zero {k : ℕ} (hk : r < k) : evenModelChern r E h k = 0 := by
  rw [evenModelChern, chernClass_eq_zero_of_rank_lt r E h k hk, map_zero]
  exact map_zero (singularEvenCohomologyOf ℚ X k)

end Roots

section Global

variable {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
  (h : ContinuousHermitianMetric E) (r : ℕ) (hr : ∀ x, Module.finrank ℂ (E x) = r)

/-- The Chern character of weight `k`, in the ring of even cohomology. -/
def evenCharacter (k : ℕ) : SingularEvenCohomology ℚ X :=
  singularEvenCohomologyOf ℚ X k (globalChernCharacterComponent E h k)

include hr in
/-- The classes of a bundle of constant rank, computed with a model fiber. -/
theorem evenClasses_eq_model :
    letI := h.fiberNormedAddCommGroup
    letI := h.fiberInnerProductSpace
    letI := nativeModelTopology E (EuclideanSpace ℂ (Fin r))
    letI := h.nativeFiberBundle r hr
    letI := h.nativeVectorBundle r hr
    (∀ k, evenChern E h k = evenModelChern r E (h.nativeModelMetric r) k) ∧
      ∀ k, evenCharacter E h k = singularEvenCohomologyOf ℚ X k
        (chernCharacterComponent r E (h.nativeModelMetric r) k) := by
  let f : C(X, X) := ContinuousMap.id X
  let e : AtiyahSinger.ComplexBundle.Iso E ((f : X → X) *ᵖ E) := (pullbackIdIso (E := E)).symm
  have hidQ (k : ℕ) : singularCohomologyPullback ℚ f k = 𝟙 (singularCohomology ℚ X k) :=
    (singularCohomologyFunctor ℚ k).map_id _
  have hidZ (k : ℕ) : singularCohomologyPullback ℤ f k = 𝟙 (singularCohomology ℤ X k) :=
    (singularCohomologyFunctor ℤ k).map_id _
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · have hc := globalChernClass_pullback_eq_chernClass E h f E h r hr e k
    rw [hidZ, ModuleCat.id_apply] at hc
    exact congrArg (fun c ↦ singularEvenCohomologyOf ℚ X k
      (singularCohomologyRationalization X (2 * k) c)) hc
  · have hc := globalChernCharacterComponent_pullback_eq_chernCharacterComponent E h f E h r hr e k
    rw [hidQ, ModuleCat.id_apply] at hc
    exact congrArg (singularEvenCohomologyOf ℚ X k) hc

include hr in
/-- The Chern character of weight one is the first Chern class. -/
theorem evenCharacter_one : evenCharacter E h 1 = evenChern E h 1 :=
  congrArg (singularEvenCohomologyOf ℚ X 1) (global_character_first E h r hr)

include hr in
/-- The Chern character of weight zero is the rank. -/
theorem evenCharacter_zero : evenCharacter E h 0 = r := by
  rw [evenCharacter, globalChernCharacterComponent_zero_of_finrank E h r hr, map_smul,
    singularEvenCohomologyOf_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]

include hr in
/-- The Chern character of weight two, for every rank. -/
theorem two_mul_evenCharacter_two :
    2 * evenCharacter E h 2 = evenChern E h 1 ^ 2 - 2 * evenChern E h 2 := by
  let := h.fiberNormedAddCommGroup
  let := h.fiberInnerProductSpace
  let := nativeModelTopology E (EuclideanSpace ℂ (Fin r))
  let := h.nativeFiberBundle r hr
  let := h.nativeVectorBundle r hr
  obtain ⟨hc, hk⟩ := evenClasses_eq_model E h r hr
  rw [hk, hc, hc]
  exact two_mul_character_two r E _

include hr in
/-- The Chern character of weight three, for every rank. -/
theorem six_mul_evenCharacter_three :
    6 * evenCharacter E h 3 = evenChern E h 1 ^ 3 -
      3 * evenChern E h 1 * evenChern E h 2 + 3 * evenChern E h 3 := by
  let := h.fiberNormedAddCommGroup
  let := h.fiberInnerProductSpace
  let := nativeModelTopology E (EuclideanSpace ℂ (Fin r))
  let := h.nativeFiberBundle r hr
  let := h.nativeVectorBundle r hr
  obtain ⟨hc, hk⟩ := evenClasses_eq_model E h r hr
  rw [hk, hc, hc, hc]
  exact six_mul_character_three r E _

include hr in
/-- Chern classes above the rank vanish. -/
theorem evenChern_eq_zero {k : ℕ} (hk : r < k) : evenChern E h k = 0 := by
  let := h.fiberNormedAddCommGroup
  let := h.fiberInnerProductSpace
  let := nativeModelTopology E (EuclideanSpace ℂ (Fin r))
  let := h.nativeFiberBundle r hr
  let := h.nativeVectorBundle r hr
  rw [(evenClasses_eq_model E h r hr).1]
  exact evenModelChern_eq_zero r E _ hk

end Global

end IndexInterop
