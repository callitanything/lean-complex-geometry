/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/Adjoint/Transpose.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Pseudodifferential.Adjoint.Basic
public import TauCeti.Analysis.Pseudodifferential.Composition.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Pseudodifferential.Composition.Quantization

/-!
# The transpose of a quantization

Let `a` be a scalar symbol of order `m` on `ℝⁿ` whose estimates hold uniformly in the position
(`TauCeti.Symbol.IsUniform`). Its quantization `Op(a)` is a continuous operator on Schwartz space
(`TauCeti.Symbol.quantizeUniformCLM`), and so is its transpose `Op(a)ᵗ` for the bilinear pairing
`⟨φ, u⟩ = ∫ φ u`: `∫ φ · Op(a) u = ∫ Op(a)ᵗ φ · u` for all Schwartz functions `u` and `φ`
(`TauCeti.Symbol.transposeUniformCLM`, `TauCeti.Symbol.integral_mul_quantizeUniformCLM`). The
transpose is obtained from the formal adjoint `Op_R(ā)`
(`TauCeti.Symbol.integral_inner_quantizeUniformCLM`) by conjugating its input and output, and it
is the only operator with this property (`TauCeti.Symbol.eq_transposeUniformCLM`). It is the
bilinear analogue of the formal adjoint, and extends `Op(a)` to tempered distributions by duality
(`TauCeti.Analysis.Pseudodifferential.TemperedDistribution`).

Since an identity between transposes is detected by testing against Schwartz functions, the rules
of the calculus on Schwartz space transpose:

* the transpose is linear in the symbol (`TauCeti.Symbol.transposeUniformCLM_add`,
  `TauCeti.Symbol.transposeUniformCLM_smul`) and depends only on its coefficient
  (`TauCeti.Symbol.transposeUniformCLM_congr`); a constant symbol `T` is its own transpose
  (`TauCeti.Symbol.transposeUniformCLM_const`);
* `Op(a)ᵗ (∂_j φ) = ∂_j (Op(a)ᵗ φ) - Op(∂_{x_j} a)ᵗ φ`
  (`TauCeti.Symbol.transposeUniformCLM_lineDerivOp`);
* `Op(a ⟪ξ, v⟫)ᵗ φ = i ∂_v (Op(a)ᵗ φ)` (`TauCeti.Symbol.transposeUniformCLM_comp_ofInner`);
* `Op(a)ᵗ (x_j φ) = x_j Op(a)ᵗ φ + i Op(∂_{ξ_j} a)ᵗ φ`
  (`TauCeti.Symbol.transposeUniformCLM_smulLeftCLM`);
* for `b` with compact spatial support, `Op(a # b)ᵗ = Op(b)ᵗ ∘ Op(a)ᵗ`
  (`TauCeti.Symbol.transposeUniformCLM_sharp`).

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §1.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open MeasureTheory Complex ComplexConjugate
open ContinuousLinearMap (adjointRealCLM)
open scoped SchwartzMap LineDeriv

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m m' : ℝ}

/-! ### The transpose on Schwartz space -/

section Transpose

variable (a : Symbol n ℂ ℂ m) (ha : a.IsUniform)

/-- **The transpose of a uniform quantization.** For a scalar symbol `a` whose estimates are
uniform in the position, the transpose `Op(a)ᵗ` of its quantization for the bilinear pairing
`⟨φ, u⟩ = ∫ φ u`, a continuous operator on Schwartz space with
`∫ φ · Op(a) u = ∫ Op(a)ᵗ φ · u` (`TauCeti.Symbol.integral_mul_quantizeUniformCLM`). It is the
formal adjoint `Op_R(ā)` with conjugated input and output, `Op(a)ᵗ φ = conj (Op_R(ā) (conj φ))`
(`TauCeti.Symbol.transposeUniformCLM_apply`). -/
def transposeUniformCLM : 𝓢(CoordinateSpace n, ℂ) →L[ℂ] 𝓢(CoordinateSpace n, ℂ) where
  toFun φ := SchwartzMap.conjCLM
    (quantizeRightUniformCLM (a.map adjointRealCLM) (ha.map _) (SchwartzMap.conjCLM φ))
  map_add' φ ψ := by simp
  map_smul' c φ := by
    rw [SchwartzMap.conjCLM_smul, map_smul, SchwartzMap.conjCLM_smul, conj_conj,
      RingHom.id_apply]
  cont := SchwartzMap.conjCLM.continuous.comp
    ((quantizeRightUniformCLM _ (ha.map _)).continuous.comp SchwartzMap.conjCLM.continuous)

/-- `Op(a)ᵗ φ = conj (Op_R(ā) (conj φ))`, where `ā` is the pointwise adjoint of the symbol. -/
theorem transposeUniformCLM_apply (φ : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    transposeUniformCLM a ha φ x = conj (quantizeRightUniformCLM (a.map adjointRealCLM)
      (ha.map _) (SchwartzMap.conjCLM φ) x) :=
  SchwartzMap.conjCLM_apply _ _

/-- **The transpose identity.** `∫ φ · Op(a) u = ∫ Op(a)ᵗ φ · u` for all Schwartz functions `u`
and `φ`. -/
theorem integral_mul_quantizeUniformCLM (u φ : 𝓢(CoordinateSpace n, ℂ)) :
    ∫ x, φ x * quantizeUniformCLM a ha u x = ∫ x, transposeUniformCLM a ha φ x * u x := by
  -- Conjugate the adjoint identity `∫ ⟪Op(a) u, conj φ⟫ = ∫ ⟪u, Op_R(ā) (conj φ)⟫`.
  have h := integral_inner_quantizeUniformCLM a ha u (SchwartzMap.conjCLM φ)
  simp only [SchwartzMap.conjCLM_apply, RCLike.inner_apply] at h
  calc ∫ x, φ x * quantizeUniformCLM a ha u x
      = conj (∫ x, conj (φ x) * conj (quantizeUniformCLM a ha u x)) := by
        rw [← integral_conj]
        simp
    _ = conj (∫ x, quantizeRightUniformCLM (a.map adjointRealCLM)
          (ha.map _) (SchwartzMap.conjCLM φ) x * conj (u x)) := by
        rw [h]
    _ = ∫ x, transposeUniformCLM a ha φ x * u x := by
        rw [← integral_conj]
        simp [transposeUniformCLM_apply]

end Transpose

/-! ### The calculus of transposes -/

section TransposeCalculus

end TransposeCalculus

end Symbol

end TauCeti
