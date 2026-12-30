module

public import ComplexGeometryHRR.ExteriorColumns
public import Mathlib.LinearAlgebra.TensorProduct.Pi

@[expose] public section

noncomputable section
namespace IndexInterop

open ComplexGeometry.DolbeaultSymbol
open scoped TensorProduct

/-- The coefficient factor comes first, as in the compact-support action. -/
def coefficientColumns (n r : ℕ) (i : ZMod 2) :
    ((Fin r → ℂ) ⊗[ℂ] exteriorPart n i) ≃ₗ[ℂ] (Fin r → exteriorPart n i) :=
  (TensorProduct.comm ℂ _ _).trans (TensorProduct.piScalarRight ℂ ℂ _ _)

variable {n r : ℕ}

theorem coefficientColumns_pure (i : ZMod 2) (c : Fin r → ℂ) (u : exteriorPart n i) :
    coefficientColumns n r i (c ⊗ₜ[ℂ] u) = (fun j ↦ c j • u) := by
  simp [coefficientColumns]

/-- Applying the Clifford map to each column is the tensor of the identity
on coefficients with the Clifford map. -/
theorem coefficientColumns_map (i : ZMod 2) (v : Euclidean n)
    (u : (Fin r → ℂ) ⊗[ℂ] exteriorPart n i) :
    coefficientColumns n r (i + 1)
      ((AtiyahSinger.cliffordSymbolParity v i).lTensor (Fin r → ℂ) u) =
      fun j ↦ AtiyahSinger.cliffordSymbolParity v i (coefficientColumns n r i u j) := by
  induction u using TensorProduct.inductionOn with
  | tmul c a => simp only [LinearMap.lTensor_tmul, coefficientColumns_pure, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy, Pi.add_apply, Pi.add_def]

theorem coefficientTensor_map (i : ZMod 2) (v : Euclidean n)
    (u : Fin r → exteriorPart n i) :
    (coefficientColumns n r (i + 1)).symm (fun j ↦ AtiyahSinger.cliffordSymbolParity v i (u j)) =
      (AtiyahSinger.cliffordSymbolParity v i).lTensor (Fin r → ℂ)
        ((coefficientColumns n r i).symm u) := by
  apply (coefficientColumns n r (i + 1)).injective
  rw [LinearEquiv.apply_symm_apply, coefficientColumns_map, LinearEquiv.apply_symm_apply]


end IndexInterop
