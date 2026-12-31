module

public import ComplexGeometryHRR.SurfaceTodd

@[expose] public section

/-!
# The third component of the Todd class

The third Todd polynomial is `c₁c₂ / 24`. The class is stated with the denominator cleared.
-/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory
open MultiplicativeSequence

theorem todd_coeff_three : PowerSeries.coeff 3 toddCharacteristicSeries = 0 := by
  have h₁ := characteristicSeries_normalization.2.2.1
  have h₂ := todd_coeff_two
  rw [toddCharacteristicSeries] at h₁ h₂ ⊢
  rw [PowerSeries.coeff_inv]
  norm_num [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    PowerSeries.coeff_zero_eq_constantCoeff, Nat.factorial] at h₁ h₂ ⊢
  norm_num [h₁, h₂]

section Polynomial

open MvPolynomial

/-- The elementary symmetric polynomials in three variables. -/
theorem esymm_fin_three (R : Type*) [CommRing R] :
    esymm (Fin 3) R 1 = X 0 + X 1 + X 2 ∧
      esymm (Fin 3) R 2 = X 0 * X 1 + X 0 * X 2 + X 1 * X 2 ∧
      esymm (Fin 3) R 3 = X 0 * X 1 * X 2 := by
  have h₂ : Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) = {{0, 1}, {0, 2}, {1, 2}} := by
    decide
  have h₃ : Finset.powersetCard 3 (Finset.univ : Finset (Fin 3)) = {{0, 1, 2}} := by
    decide
  refine ⟨by rw [esymm_one, Fin.sum_univ_three], ?_, ?_⟩
  · rw [esymm, h₂, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp [add_assoc]
  · rw [esymm, h₃, Finset.sum_singleton]
    simp [mul_assoc]

/-- The third Todd polynomial is `c₁c₂ / 24`. -/
theorem todd_polynomial_three :
    24 * polynomial toddCharacteristicSeries 3 = (X 0 : MvPolynomial (Fin 3) ℚ) * X 1 := by
  obtain ⟨e₁, e₂, -⟩ := esymm_fin_three ℚ
  apply esymmAlgHom_fin_injective ℚ (n := 3) (m := 3) le_rfl
  apply Subtype.ext
  simp only [esymmAlgHom_apply]
  simp only [map_mul, map_ofNat, aeval_X,
    polynomial_esymm _ characteristicSeries_normalization.1]
  change 24 * PowerSeries.coeff 3 (rootProduct toddCharacteristicSeries 3) =
    esymm (Fin 3) ℚ 1 * esymm (Fin 3) ℚ 2
  rw [e₁, e₂, rootProduct, Fin.prod_univ_three, PowerSeries.coeff_mul]
  norm_num [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, PowerSeries.coeff_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, characteristicSeries_normalization.1,
    characteristicSeries_normalization.2.2.1, todd_coeff_two, todd_coeff_three]
  have h₁ : (24 : MvPolynomial (Fin 3) ℚ) * C (1 / 2) * C (1 / 12) = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using
      congrArg (C (σ := Fin 3)) (show (24 : ℚ) * (1 / 2) * (1 / 12) = 1 by norm_num)
  have h₂ : (24 : MvPolynomial (Fin 3) ℚ) * C (1 / 2) ^ 3 = 3 := by
    simpa only [map_mul, map_ofNat, map_pow] using
      congrArg (C (σ := Fin 3)) (show (24 : ℚ) * (1 / 2) ^ 3 = 3 by norm_num)
  linear_combination (X 0 ^ 2 * (X 1 + X 2) + X 1 ^ 2 * (X 0 + X 2) + X 2 ^ 2 * (X 0 + X 1)) * h₁ +
    X 0 * X 1 * X 2 * h₂

end Polynomial

universe u v

variable {X : Type u} [TopologicalSpace X]
  (E : X → Type v) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E] (h : ContinuousHermitianMetric E)

/-- The rational Chern class of weight `k`, in degree `2k`, as an element of the commutative
ring of even cohomology. -/
def evenChern (k : ℕ) : SingularEvenCohomology ℚ X :=
  singularEvenCohomologyOf ℚ X k (rationalChern E h k)

/-- The Todd class of weight three is `c₁c₂ / 24`. -/
theorem twentyFour_mul_todd_three :
    24 * singularEvenCohomologyOf ℚ X 3 (toddClassComponent E h 3) =
      evenChern E h 1 * evenChern E h 2 := by
  let q (i : Fin 3) := evenChern E h (i.val + 1)
  have hq : singularEvenCohomologyOf ℚ X 3 (toddClassComponent E h 3) =
      MvPolynomial.aeval q (polynomial toddCharacteristicSeries 3) :=
    singularEvenCohomologyOf_weightedPolynomial X (fun i : Fin 3 ↦ i.val + 1)
      (fun i ↦ rationalChern E h (i.val + 1)) _ _
      (polynomial_isWeightedHomogeneous toddCharacteristicSeries 3)
  have hp := congrArg (MvPolynomial.aeval q) todd_polynomial_three
  rw [map_mul, map_ofNat, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at hp
  rw [hq]
  exact hp

end IndexInterop
