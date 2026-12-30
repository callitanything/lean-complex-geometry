module

public import ComplexGeometryHRR.ThomProduct

@[expose] public section

/-! The degree-four Todd polynomial for the actual rational Chern classes. -/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory
open MultiplicativeSequence

theorem todd_coeff_two : PowerSeries.coeff 2 toddCharacteristicSeries = (1 / 12 : ℚ) := by
  have h := characteristicSeries_normalization.2.2.1
  rw [toddCharacteristicSeries] at h ⊢
  norm_num [Nat.factorial] at h
  rw [PowerSeries.coeff_inv]
  norm_num [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    PowerSeries.coeff_zero_eq_constantCoeff, Nat.factorial, h]

open MvPolynomial in
theorem todd_polynomial_two :
    12 * polynomial toddCharacteristicSeries 2 =
      (X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 + X 1 := by
  have hp : Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin 2))
  have he : esymm (Fin 2) ℚ 2 = X 0 * X 1 := by
    rw [esymm, hp, Finset.sum_singleton, Fin.prod_univ_two]
  apply esymmAlgHom_fin_injective ℚ (n := 2) (m := 2) le_rfl
  apply Subtype.ext
  simp only [esymmAlgHom_apply]
  simp only [map_mul, map_ofNat, map_add, map_pow, aeval_X,
    polynomial_esymm _ characteristicSeries_normalization.1]
  change 12 * PowerSeries.coeff 2 (rootProduct toddCharacteristicSeries 2) =
    (esymm (Fin 2) ℚ 1)^2 + esymm (Fin 2) ℚ 2
  rw [he, esymm_one, Fin.sum_univ_two, rootProduct, Fin.prod_univ_two, PowerSeries.coeff_mul]
  norm_num [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    PowerSeries.coeff_zero_eq_constantCoeff, characteristicSeries_normalization.1,
    characteristicSeries_normalization.2.2.1, todd_coeff_two]
  have ha : (C (1 / 12 : ℚ) : MvPolynomial (Fin 2) ℚ) * 12 = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using
      congrArg (C (σ := Fin 2)) (show (1 / 12 : ℚ) * 12 = 1 by norm_num)
  have hb : (C (1 / 2 : ℚ) : MvPolynomial (Fin 2) ℚ) ^ 2 * 12 = 3 := by
    simpa only [map_mul, map_ofNat, map_pow] using
      congrArg (C (σ := Fin 2)) (show (1 / 2 : ℚ) ^ 2 * 12 = 3 by norm_num)
  calc
    _ = C (1 / 12 : ℚ) * 12 * ((X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 + X 1 ^ 2) +
        C (1 / 2 : ℚ) ^ 2 * 12 * (X 0 * X 1) := by ring
    _ = _ := by rw [ha, hb]; ring

universe u v

variable {X : Type u} [TopologicalSpace X]
  (E : X → Type v) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E] (h : ContinuousHermitianMetric E)

def rationalChern (k : ℕ) : singularCohomology ℚ X (2 * k) :=
  singularCohomologyRationalization X (2 * k) (globalChernClass E h k)

/-- Clear the denominator before pairing with a fundamental class. -/
theorem twelve_smul_todd_two :
    (12 : ℕ) • toddClassComponent E h 2 =
      singularCohomologyEvenCup ℚ X 1 1
        (rationalChern E h 1)
        (rationalChern E h 1) +
      rationalChern E h 2 := by
  let q (i : Fin 2) := singularEvenCohomologyOf ℚ X (i.val + 1)
    (rationalChern E h (i.val + 1))
  apply singularEvenCohomologyOf_injective ℚ X 2
  have hq : singularEvenCohomologyOf ℚ X 2 (toddClassComponent E h 2) =
      MvPolynomial.aeval q (polynomial toddCharacteristicSeries 2) :=
    singularEvenCohomologyOf_weightedPolynomial X (fun i : Fin 2 ↦ i.val + 1)
      (fun i ↦ rationalChern E h (i.val + 1)) _ _
      (polynomial_isWeightedHomogeneous toddCharacteristicSeries 2)
  rw [map_nsmul, hq, map_add]
  have hp := congrArg (MvPolynomial.aeval q) todd_polynomial_two
  rw [map_mul, map_ofNat, map_add, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X, pow_two] at hp
  rw [nsmul_eq_mul, Nat.cast_ofNat]
  change 12 * MvPolynomial.aeval q (polynomial toddCharacteristicSeries 2) =
    singularEvenCohomologyOf ℚ X (1 + 1) _ + q 1
  rw [singularEvenCohomologyOf_cup]
  exact hp

variable [CompactSpace X] [T2Space X]

theorem character_one_series :
    series (fun i ↦ chernCharacterKZeroComponent X i (1 : ComplexKZero X)) = 1 := by
  apply PowerSeries.ext
  intro j
  rw [series, PowerSeries.coeff_mk, chernCharacterKZeroComponent_one,
    singularEvenCohomologyOf_degreeTwoPow, map_zero]
  cases j <;> simp

theorem thom_product_unit
    (F : X → Type u) [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F] (g : ContinuousHermitianMetric F)
    (r : ℕ) (hr : ∀ x, Module.finrank ℂ (F x) = r) :
    signedThomProduct g r hr 1 = toddClassComponent F g := by
  rw [thom_product_components]
  apply series_ext
  rw [series_cup, character_one_series, one_mul]

/-- The weight-two term in the supported calculation for an untwisted
rank-two Thom image, expressed by the actual integral Chern classes. -/
theorem thom_rank_two_characteristic_class
    (F : X → Type u) [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F] (g : ContinuousHermitianMetric F)
    (hr : ∀ x, Module.finrank ℂ (F x) = 2) :
    (12 : ℕ) • signedThomProduct g 2 hr 1 2 =
      singularCohomologyRationalization X 4
        (singularCohomologyEvenCup ℤ X 1 1 (globalChernClass F g 1) (globalChernClass F g 1)
          + globalChernClass F g 2) := by
  rw [thom_product_unit, twelve_smul_todd_two]
  have hc := singularCohomologyRationalization_evenCup X 1 1
    (globalChernClass F g 1) (globalChernClass F g 1)
  rw [map_add]
  exact congrArg (fun z : singularCohomology ℚ X 4 ↦ z + rationalChern F g 2) hc.symm

end IndexInterop
