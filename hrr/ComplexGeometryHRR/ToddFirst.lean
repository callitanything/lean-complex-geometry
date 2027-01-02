module

public import ComplexGeometryHRR.MetricConjugateKClass
public import ComplexGeometryHRR.SurfaceTodd
public import ComplexGeometryHRR.FlagReverse
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.ReduceModChar
public import AtiyahSinger.Topology.CharacteristicSeries

@[expose] public section

/-! The first Todd component is half the first rational Chern class. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory
open MultiplicativeSequence MvPolynomial

theorem todd_polynomial_one :
    2 * polynomial toddCharacteristicSeries 1 = (X 0 : MvPolynomial (Fin 1) ℚ) := by
  apply esymmAlgHom_fin_injective ℚ (n := 1) (m := 1) le_rfl
  apply Subtype.ext
  simp only [esymmAlgHom_apply, map_mul, map_ofNat, aeval_X, Fin.val_zero, zero_add]
  change (2 : MvPolynomial (Fin 1) ℚ) *
    ((esymmAlgHom (Fin 1) ℚ 1) (polynomial toddCharacteristicSeries 1) : MvPolynomial (Fin 1) ℚ) = _
  rw [esymmAlgHom_apply]
  rw [polynomial_esymm _ characteristicSeries_normalization.1]
  change 2 * PowerSeries.coeff 1 (rootProduct toddCharacteristicSeries 1) =
    esymm (Fin 1) ℚ 1
  simp only [rootProduct, Fin.prod_univ_one, esymm_one]
  simp [characteristicSeries_normalization.2.2.1]
  have hc : (2 : MvPolynomial (Fin 1) ℚ) * C (1 / 2 : ℚ) = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using
      congrArg (C (σ := Fin 1)) (show (2 : ℚ) * (1 / 2) = 1 by norm_num)
  rw [one_div] at hc
  rw [← mul_assoc, hc, one_mul]

end IndexInterop
