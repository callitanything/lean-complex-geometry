/-
Portions adapted from Lean-Atiyah-Singer, revision 687bb244144ef6153199ae953fc63610221267e4.
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
Modified for lean-complex-geometry. Expose the series identities for reuse.
-/
module

public import AtiyahSinger.Topology.InverseTodd

@[expose] public section

/-!
Encode rational cohomology in even degrees by its homogeneous inclusions.
The variable records half the cohomological degree.
-/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory

universe u
variable {X : Type u} [TopologicalSpace X]

/-- Keep the weight of each cohomology component, including weight zero. -/
def series (a : ∀ j, singularCohomology ℚ X (2 * j)) :
    PowerSeries (SingularEvenCohomology ℚ X) :=
  PowerSeries.mk fun j ↦ singularEvenCohomologyOf ℚ X j (a j)

theorem series_ext {a b : ∀ j, singularCohomology ℚ X (2 * j)}
    (hab : series a = series b) : a = b := by
  funext j
  apply singularEvenCohomologyOf_injective ℚ X j
  simpa only [series, PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff j) hab

/-- Multiplication has exactly the degree shifts used in the Todd and Thom formulas. -/
theorem coeff_series_mul (a b : ∀ j, singularCohomology ℚ X (2 * j)) (k : ℕ) :
    PowerSeries.coeff k (series a * series b) =
      singularEvenCohomologyOf ℚ X k (∑ i : Fin (k + 1),
        (eqToIso (by congr 1; omega) :
          singularCohomology ℚ X (2 * (i.val + (k - i.val))) ≅
            singularCohomology ℚ X (2 * k)).hom
          (singularCohomologyEvenCup ℚ X i.val (k - i.val) (a i.val) (b (k - i.val)))) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (series a) * PowerSeries.coeff j (series b)) k,
    ← Fin.sum_univ_eq_sum_range
      (fun i ↦ PowerSeries.coeff i (series a) * PowerSeries.coeff (k - i) (series b)) (k + 1),
    map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [singularEvenCohomologyOf_eqToIso ℚ X (by omega), singularEvenCohomologyOf_cup]
  simp only [series, PowerSeries.coeff_mk]

/-- The component in the half-degree grading, with the original cup product. -/
def cupSeries (a b : ∀ j, singularCohomology ℚ X (2 * j)) (k : ℕ) :
    singularCohomology ℚ X (2 * k) :=
  ∑ i : Fin (k + 1),
    (eqToIso (by congr 1; omega) :
      singularCohomology ℚ X (2 * (i.val + (k - i.val))) ≅
        singularCohomology ℚ X (2 * k)).hom
      (singularCohomologyEvenCup ℚ X i.val (k - i.val) (a i.val) (b (k - i.val)))

theorem series_cup (a b : ∀ j, singularCohomology ℚ X (2 * j)) :
    series (cupSeries a b) = series a * series b := by
  apply PowerSeries.ext
  intro k
  rw [coeff_series_mul, series, PowerSeries.coeff_mk]
  rfl

/-- The weight `k` part of a product, as a sum in the ring of even cohomology. -/
theorem singularEvenCohomologyOf_cupSeries (a b : ∀ j, singularCohomology ℚ X (2 * j)) (k : ℕ) :
    singularEvenCohomologyOf ℚ X k (cupSeries a b k) = ∑ i ∈ Finset.antidiagonal k,
      singularEvenCohomologyOf ℚ X i.1 (a i.1) * singularEvenCohomologyOf ℚ X i.2 (b i.2) := by
  have h := congrArg (PowerSeries.coeff k) (series_cup a b)
  rw [PowerSeries.coeff_mul] at h
  simpa only [series, PowerSeries.coeff_mk] using h

theorem series_sign_constant (a : ∀ j, singularCohomology ℚ X (2 * j)) (r : ℕ) :
    series (fun j ↦ (-1 : ℚ) ^ r • a j) =
      PowerSeries.C ((-1 : SingularEvenCohomology ℚ X) ^ r) * series a := by
  apply PowerSeries.ext
  intro j
  rw [PowerSeries.coeff_C_mul]
  simp only [series, PowerSeries.coeff_mk, map_smul]
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', pow_succ', mul_smul, ih, mul_assoc, neg_one_mul, neg_one_smul]

theorem series_sign (a : ∀ j, singularCohomology ℚ X (2 * j)) (r : ℕ) :
    series (fun j ↦ (-1 : ℚ) ^ (r + j) • a j) =
      PowerSeries.C ((-1 : SingularEvenCohomology ℚ X) ^ r) *
        PowerSeries.rescale (-1) (series a) := by
  apply PowerSeries.ext
  intro j
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, ← mul_assoc, ← pow_add]
  simp only [series, PowerSeries.coeff_mk, map_smul]
  generalize r + j = k
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ', mul_smul, ih, mul_assoc, neg_one_mul, neg_one_smul]

theorem triangular_sign_cancel {R : Type*} [CommRing R] (d : ℕ) :
    (-1 : R) ^ ((2 * d) * (2 * d + 1) / 2) * (-1) ^ d = 1 := by
  rw [← pow_add, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    show d * (2 * d + 1) + d = 2 * (d * (d + 1)) by ring, pow_mul]
  simp

variable (E : X → Type u) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E] (h : ContinuousHermitianMetric E)

theorem todd_series_mul_inverse :
    series (toddClassComponent E h) * series (inverseToddClassComponent E h) = 1 := by
  apply PowerSeries.ext
  intro k
  rw [coeff_series_mul, toddClassComponent_mul_inverse,
    singularEvenCohomologyOf_degreeTwoPow, map_zero]
  cases k <;> simp

end IndexInterop
