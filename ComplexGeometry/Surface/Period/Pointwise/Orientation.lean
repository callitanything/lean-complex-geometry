module

public import ComplexGeometry.Surface.Period.Pointwise.Trace
public import TauCeti.LinearAlgebra.Complex.Orientation
public import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Oriented real bases and the sign of the square
-/

@[expose] public noncomputable section

open ContinuousAlternatingMap Complex Module TauCeti

namespace ComplexGeometry.SurfaceAnalysis
namespace Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {ω : E [⋀^Fin 2]→L[ℝ] ℝ}

set_option maxHeartbeats 620000

def realBasis (b : Basis (Fin 2) ℂ E) : Basis (Fin 4) ℝ E :=
  b.complexToReal.reindex (complexRealIndexEquiv 2)

omit [FiniteDimensional ℂ E] in
theorem realBasis_apply (b : Basis (Fin 2) ℂ E) :
    ⇑(realBasis b) = ![b 0,I • b 0,b 1,I • b 1] := by
  funext i
  obtain ⟨⟨i,j⟩,rfl⟩ := (complexRealIndexEquiv 2).surjective i
  rw [realBasis,Basis.reindex_apply,Equiv.symm_apply_apply,Basis.complexToReal_apply]
  have h00 : complexRealIndexEquiv 2 (0,0) = 0 := by
    apply Fin.ext; rw [complexRealIndexEquiv_apply_val]; rfl
  have h01 : complexRealIndexEquiv 2 (0,1) = 1 := by
    apply Fin.ext; rw [complexRealIndexEquiv_apply_val]; rfl
  have h10 : complexRealIndexEquiv 2 (1,0) = 2 := by
    apply Fin.ext; rw [complexRealIndexEquiv_apply_val]; rfl
  have h11 : complexRealIndexEquiv 2 (1,1) = 3 := by
    apply Fin.ext; rw [complexRealIndexEquiv_apply_val]; rfl
  fin_cases i <;> fin_cases j <;> simp [h00,h01,h10,h11]

theorem realBasis_orientation (b : Basis (Fin 2) ℂ E) (h : finrank ℂ E = 2) :
    (realBasis b).orientation =
      Orientation.reindex ℝ E (finCongr (show 2 * finrank ℂ E = 4 by omega)) (complexOrientation E) := by
  rw [realBasis,Basis.orientation_reindex]
  exact b.complexOrientation_eq_reindex h.symm

omit [FiniteDimensional ℂ E] in
theorem eval_realBasis (A : E [⋀^Fin 4]→L[ℝ] ℝ) (e : Basis (Fin 4) ℝ E) (u : Fin 4 → E) :
    A u = A e * e.det u := by
  exact DFunLike.congr_fun (A.toAlternatingMap.eq_smul_basis_det e) u

omit [FiniteDimensional ℂ E] in
theorem eval_pair_nonneg (A : E [⋀^Fin 4]→L[ℝ] ℝ) (b : Basis (Fin 2) ℂ E)
    (hn : 0 ≤ A (realBasis b)) (u v : E) :
    0 ≤ A ![u,I • u,v,I • v] := by
  let L : E →ₗ[ℂ] E := b.constr ℂ ![u,v]
  have hL : (L.restrictScalars ℝ) ∘ (realBasis b) = ![u,I • u,v,I • v] := by
    have h0 : L (b 0) = u := b.constr_basis ℂ ![u,v] 0
    have h1 : L (b 1) = v := b.constr_basis ℂ ![u,v] 1
    rw [realBasis_apply]
    funext j
    simp only [Function.comp_apply, LinearMap.restrictScalars_apply]
    fin_cases j <;> simp [h0,h1]
  rw [← hL,eval_realBasis A (realBasis b),Basis.det_comp,Basis.det_self,mul_one]
  exact mul_nonneg hn L.det_restrictScalars_nonneg

theorem Invariant.square_negative_of_ne_zero (hw : Invariant ω)
    {ι : Type*} [Fintype ι] (e : ι → E)
    (he : ∀ l : E →ₗ[ℝ] ℝ, (∀ i, l (e i) = 0) → l = 0)
    (ht : ∑ i, ω ![e i,I • e i] = 0)
    (h : finrank ℂ E = 2) (hne : ω ≠ 0)
    (c : Basis (Fin 4) ℝ E)
    (hc : c.orientation =
      Orientation.reindex ℝ E (finCongr (show 2 * finrank ℂ E = 4 by omega)) (complexOrientation E)) :
    wedgePow ω 2 c < 0 := by
  let b := Module.finBasisOfFinrankEq ℂ E h
  have hor : (realBasis b).orientation = c.orientation := (realBasis_orientation b h).trans hc.symm
  have hpos := ((realBasis b).orientation_eq_iff_det_pos c).1 hor
  have hneg : wedgePow ω 2 (realBasis b) < 0 := by
    by_contra! h
    exact hne (hw.zero_of_trace e he ht (eval_pair_nonneg (wedgePow ω 2) b h))
  rw [eval_realBasis _ (realBasis b)]
  exact mul_neg_of_neg_of_pos hneg hpos

end Pointwise
end ComplexGeometry.SurfaceAnalysis
