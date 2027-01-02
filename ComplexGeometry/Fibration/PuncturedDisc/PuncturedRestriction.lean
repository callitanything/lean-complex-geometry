module

import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.GDelta.MetrizableSpace
public import TauCeti.Geometry.Manifold.Instances.NonzeroVectors

/-!
# Restricting a biholomorphism to the punctured model
-/

@[expose] public noncomputable section

open Function Set Module TauCeti
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
  [FiniteDimensional ℂ E]

omit [Nontrivial E] in
theorem contMDiff_of_complex_differentiable {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} (hf : Differentiable ℂ f) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f := by
  have ha := hf.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ
  exact (contDiffOn_univ.mp ha.contDiffOn_of_completeSpace).contMDiff

local instance : CompleteSpace E := FiniteDimensional.completeSpace ℂ E

/-- A biholomorphism preserving the origin restricts to a biholomorphism
of the open manifold of nonzero vectors. -/
def restrictPunctured (F : E ≃ₜ E) (hf : Differentiable ℂ F)
    (hi : Differentiable ℂ F.symm) (hz : F 0 = 0) :
    {x : E // x ≠ 0} ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ {x : E // x ≠ 0} where
  toFun x := ⟨F x.val, fun h ↦ x.property (F.injective (h.trans hz.symm))⟩
  invFun x := ⟨F.symm x.val, fun h ↦ x.property ((F.symm_apply_eq.mp h).trans hz)⟩
  left_inv x := Subtype.ext (F.symm_apply_apply x.val)
  right_inv x := Subtype.ext (F.apply_symm_apply x.val)
  contMDiff_toFun := contMDiff_nonZero_iff.mpr
    ((contMDiff_of_complex_differentiable hf).comp contMDiff_val_nonZero)
  contMDiff_invFun := contMDiff_nonZero_iff.mpr
    ((contMDiff_of_complex_differentiable hi).comp contMDiff_val_nonZero)

@[simp] theorem restrictPunctured_apply (F : E ≃ₜ E) (hf : Differentiable ℂ F)
    (hi : Differentiable ℂ F.symm) (hz : F 0 = 0) (x : {x : E // x ≠ 0}) :
    (restrictPunctured F hf hi hz x).val = F x.val := rfl

end ComplexGeometry
