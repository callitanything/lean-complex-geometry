module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Exterior powers of covectors as alternating forms

A product of covectors is sent to the determinant of their values. There
is no factorial factor and no sign.
-/

@[expose] public noncomputable section

open Function Module exteriorPower

namespace ComplexGeometry.ANNSComparison

section Pairing

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {p : ℕ}

/-- Pulling back covectors is adjoint to pushing forward vectors. -/
theorem pairingDual_map_dualMap (g : V →ₗ[ℂ] W) (w : ⋀[ℂ]^p (Dual ℂ W)) (y : ⋀[ℂ]^p V) :
    pairingDual ℂ V p (exteriorPower.map p g.dualMap w) y =
      pairingDual ℂ W p w (exteriorPower.map p g y) := by
  have h : (pairingDual ℂ V p).comp (exteriorPower.map p g.dualMap) =
      (exteriorPower.map p g).dualMap.comp (pairingDual ℂ W p) := by
    apply exteriorPower.linearMap_ext
    ext f
    simp only [LinearMap.compAlternatingMap_apply,LinearMap.comp_apply,map_apply_ιMulti,
      LinearMap.dualMap_apply,pairingDual_ιMulti_ιMulti]
    rfl
  exact LinearMap.congr_fun (LinearMap.congr_fun h w) y

end Pairing

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (p : ℕ)

/-- An exterior power of covectors on the coordinate space, as an
alternating form on the model space. -/
def formModelEquiv : ⋀[ℂ]^p (Dual ℂ (Fin n → ℂ)) ≃ₗ[ℂ] (E [⋀^Fin p]→L[ℂ] ℂ) :=
  (((LinearEquiv.ofBijective _ (bijective_pairingDual ℂ (Fin n → ℂ) p)).trans
    alternatingMapLinearEquiv.symm).trans
      AlternatingMap.toContinuousAlternatingMap).trans
        e.symm.continuousAlternatingMapCongrLeft.toLinearEquiv

variable {E p}

theorem formModelEquiv_apply (w : ⋀[ℂ]^p (Dual ℂ (Fin n → ℂ))) (v : Fin p → E) :
    formModelEquiv E e p w v = pairingDual ℂ (Fin n → ℂ) p w (ιMulti ℂ p (e ∘ v)) := by
  change AlternatingMap.toContinuousAlternatingMap
    (alternatingMapLinearEquiv.symm (pairingDual ℂ (Fin n → ℂ) p w)) (e ∘ v) = _
  rw [AlternatingMap.coe_toContinuousAlternatingMap,alternatingMapLinearEquiv_symm_apply,LinearMap.compAlternatingMap_apply]

theorem formModelEquiv_ιMulti (f : Fin p → Dual ℂ (Fin n → ℂ)) (v : Fin p → E) :
    formModelEquiv E e p (ιMulti ℂ p f) v = Matrix.det (.of fun i j ↦ f j (e (v i))) := by
  rw [formModelEquiv_apply,pairingDual_ιMulti_ιMulti]
  rfl

/-- A form of degree zero has its single coefficient as value. -/
theorem formModelEquiv_zero (u : ⋀[ℂ]^0 (Dual ℂ (Fin n → ℂ))) (v : Fin 0 → E) :
    formModelEquiv E e 0 u v = zeroEquiv ℂ _ u := by
  let w := ιMulti ℂ 0 (fun i : Fin 0 ↦ (i.elim0 : Dual ℂ (Fin n → ℂ)))
  have hw : zeroEquiv ℂ _ w = 1 := zeroEquiv_ιMulti _
  have hu : u = zeroEquiv ℂ _ u • w := by
    apply (zeroEquiv ℂ _).injective
    rw [map_smul,hw,smul_eq_mul,mul_one]
  have h1 : formModelEquiv E e 0 w v = 1 := by
    rw [formModelEquiv_ιMulti]
    exact Matrix.det_fin_zero
  conv_lhs => rw [hu,map_smul]
  change zeroEquiv ℂ _ u * formModelEquiv E e 0 w v = _
  rw [h1,mul_one]

end ComplexGeometry.ANNSComparison
