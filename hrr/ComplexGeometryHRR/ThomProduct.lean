/-
Portions adapted from Lean-Atiyah-Singer, revision 687bb244144ef6153199ae953fc63610221267e4.
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
Modified for lean-complex-geometry. Cancel the two signs and the reversed Todd series.
-/
module

public import ComplexGeometryHRR.ToddSeries
public import AtiyahSinger.Topology.ComplexThomCharacter

@[expose] public section

/-!
The fiber integral of the character of the actual complex Thom image,
with the exterior convention of the index library.
-/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory

attribute [local instance] t2Space_totalSpace locallyCompactSpace_totalSpace

universe u
variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
  (h : ContinuousHermitianMetric E) (r : ℕ) (hr : ∀ x, Module.finrank ℂ (E x) = r)

/-- First take the supported Thom image and then integrate its character. -/
def thomImageComponent (u : ComplexKZero X) (j : ℕ) : singularCohomology ℚ X (2 * j) :=
  h.complexCohomologyFiberIntegral r hr (2 * j)
    ((eqToIso (by congr 1; omega) :
      compactSupportCohomology ℚ (TotalSpace Unit E) (2 * (r + j)) ≅
        compactSupportCohomology ℚ (TotalSpace Unit E) (2 * j + 2 * r)).hom
      (h.compactSupportChernCharacterComponent r hr (r + j)
        (h.supportedThomHom ((compactSupportKZeroCompactEquiv X).symm u))))

theorem character_thom_series (u : ComplexKZero X) :
    series (thomImageComponent h r hr u) =
      series (fun i ↦ chernCharacterKZeroComponent X i u) *
      (PowerSeries.C ((-1 : SingularEvenCohomology ℚ X) ^ r) *
        PowerSeries.rescale (-1) (series (inverseToddClassComponent E h))) := by
  rw [← series_sign]
  apply PowerSeries.ext
  intro j
  rw [coeff_series_mul, series, PowerSeries.coeff_mk, thomImageComponent,
    h.fiberIntegral_chernCharacter_supportedThom r hr]
  simp_rw [h.complexThomDefectComponent_eq_inverseTodd r hr]

/-- Cancel the conjugate-root Todd series and both signs in all weights. -/
theorem thom_character_todd_cancel (u : ComplexKZero X) :
    PowerSeries.C ((-1 : SingularEvenCohomology ℚ X) ^ ((2 * r) * (2 * r + 1) / 2)) *
        series (thomImageComponent h r hr u) *
        (series (toddClassComponent E h) *
          PowerSeries.rescale (-1) (series (toddClassComponent E h))) =
      series (fun i ↦ chernCharacterKZeroComponent X i u) * series (toddClassComponent E h) := by
  rw [character_thom_series]
  let R := SingularEvenCohomology ℚ X
  let T := series (toddClassComponent E h)
  let I := series (inverseToddClassComponent E h)
  let χ := series (fun i ↦ chernCharacterKZeroComponent X i u)
  let τ := PowerSeries.rescale (-1 : R)
  let c := (-1 : R) ^ ((2 * r) * (2 * r + 1) / 2)
  let e := (-1 : R) ^ r
  calc
    _ = PowerSeries.C (c * e) * τ (T * I) * (χ * T) := by
      rw [map_mul, map_mul]
      dsimp only [χ, T, I, c, e, τ, R]
      ac_rfl
    _ = _ := by
      have hc : c * e = 1 := triangular_sign_cancel r
      have ht : T * I = 1 := todd_series_mul_inverse E h
      rw [hc, ht, map_one, map_one, one_mul, one_mul]

/-- A class on the base. The sign uses real dimension twice the complex rank.
The second Todd factor is obtained by negating formal roots. -/
def signedThomProduct (u : ComplexKZero X) (k : ℕ) : singularCohomology ℚ X (2 * k) :=
  (-1 : ℚ) ^ ((2 * r) * (2 * r + 1) / 2) •
    cupSeries (thomImageComponent h r hr u)
      (cupSeries (toddClassComponent E h) (fun j ↦ (-1 : ℚ) ^ j • toddClassComponent E h j)) k

theorem thom_product_components (u : ComplexKZero X) :
    signedThomProduct h r hr u =
      cupSeries (fun j ↦ chernCharacterKZeroComponent X j u) (toddClassComponent E h) := by
  have hneg := series_sign (toddClassComponent E h) 0
  simp only [Nat.zero_add, pow_zero, map_one, one_mul] at hneg
  apply series_ext
  unfold signedThomProduct
  rw [series_sign_constant, series_cup, series_cup, hneg, series_cup, ← mul_assoc (PowerSeries.C _)]
  exact thom_character_todd_cancel h r hr u

end IndexInterop
