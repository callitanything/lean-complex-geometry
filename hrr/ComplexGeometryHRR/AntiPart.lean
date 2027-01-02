module

public import ComplexGeometry.Analysis.Dolbeault.MetricSymbol
public import ANNS.ChapterIII.NormalizedDualBound

@[expose] public section

noncomputable section

namespace IndexInterop

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.OneOne ANNS.ChapterIII.Bidegree.FiberHodge
open ANNS.ChapterIII.Wirtinger Complex
open scoped ComplexConjugate Matrix

variable {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F']

/-- Antiholomorphic part of a real functional. No Hermitian structure is used. -/
def antiholomorphicPart (ξ : F →L[ℝ] ℝ) (v : F) : ℂ :=
  ((ξ v : ℂ) + I * (ξ (I • v) : ℂ)) / 2

theorem antiholomorphicPart_real (ξ : F →L[ℝ] ℝ) (v : F) :
    2 * (antiholomorphicPart ξ v).re = ξ v := by
  simp [antiholomorphicPart]
  ring

theorem antiholomorphicPart_injective :
    Function.Injective (antiholomorphicPart (F := F)) := by
  intro ξ η h
  ext v
  exact (antiholomorphicPart_real ξ v).symm.trans
    (by rw [h, antiholomorphicPart_real])

theorem antiholomorphicPart_smul (ξ : F →L[ℝ] ℝ) (v : F) (z : ℂ) :
    antiholomorphicPart ξ (z • v) = conj z * antiholomorphicPart ξ v := by
  have decomp (a : ℂ) : a • v = a.re • v + a.im • (I • v) := by
    rw [← IsScalarTower.algebraMap_smul ℂ a.re v, ← IsScalarTower.algebraMap_smul ℂ a.im (I • v),
      smul_smul, ← add_smul]
    exact congrArg (· • v) (Complex.re_add_im a).symm
  rw [antiholomorphicPart, smul_smul, decomp z, decomp (I * z), antiholomorphicPart]
  simp only [map_add, map_smul, smul_eq_mul, ofReal_add, ofReal_mul, I_mul_re, I_mul_im]
  apply Complex.ext <;> simp <;> ring

theorem antiholomorphicPart_pull (A : F →L[ℂ] F') (ξ : F' →L[ℝ] ℝ) (v : F) :
    antiholomorphicPart (ξ.comp (A.restrictScalars ℝ)) v = antiholomorphicPart ξ (A v) := by
  simp [antiholomorphicPart]

theorem antiholomorphicPart_normal {m : ℕ} (B : Mat m) (ξ : H m →L[ℝ] ℝ) (i : Fin m) :
    dualSide .anti B ξ 0 i = antiholomorphicPart ξ (B *ᵥ OneOne.e i) := by
  change conj (D (ofRealCLM ∘ ξ) 0 (B *ᵥ OneOne.e i)) = _
  rw [D, fderiv_comp 0 ofRealCLM.differentiableAt ξ.differentiableAt,
    ofRealCLM.fderiv, ContinuousLinearMap.fderiv]
  simp [antiholomorphicPart, sub_eq_add_neg, map_ofNat]


end IndexInterop
