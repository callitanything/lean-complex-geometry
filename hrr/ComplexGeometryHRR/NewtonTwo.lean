module

public import ComplexGeometryHRR.DualLowChern

@[expose] public section

/-! The weight-two Newton polynomial in two Chern variables. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger MvPolynomial

set_option maxHeartbeats 600000 in
theorem newton_polynomial_two :
    newtonPowerSumPolynomial 2 2 = (X 0 : MvPolynomial (Fin 2) ℤ) ^ 2 - 2 * X 1 := by
  have hp : Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin 2))
  have he : esymm (Fin 2) ℤ 2 = X 0 * X 1 := by
    rw [esymm, hp, Finset.sum_singleton, Fin.prod_univ_two]
  apply esymmAlgHom_fin_injective ℤ (n := 2) (m := 2) le_rfl
  apply Subtype.ext
  simp only [esymmAlgHom_apply, map_sub, map_mul, map_ofNat, map_pow,
    newtonPowerSumPolynomial_esymm]
  change psum (Fin 2) ℤ 2 =
    ((esymmAlgHom (Fin 2) ℤ 2) (X 0) : MvPolynomial (Fin 2) ℤ)^2 -
      2 * ((esymmAlgHom (Fin 2) ℤ 2) (X 1) : MvPolynomial (Fin 2) ℤ)
  rw [esymmAlgHom_apply, esymmAlgHom_apply, aeval_X, aeval_X]
  change psum (Fin 2) ℤ 2 = (esymm (Fin 2) ℤ 1)^2 - 2 * esymm (Fin 2) ℤ 2
  rw [he, esymm_one]
  simp [psum, Fin.sum_univ_two]
  ring

end IndexInterop
