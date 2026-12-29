/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/Restriction.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Distribution.SmulLeft
import TauCeti.Analysis.Distribution.TestFunction.Postcomp

/-!
# Restriction of distributions to open subsets

A test function on an open set `Ω' ⊆ Ω`, extended by zero, is a test function on `Ω`
(`TestFunction.monoCLM`). Transposing, a distribution `T` on `Ω` restricts to the distribution
`T|_{Ω'} : φ ↦ T φ` on `Ω'`. This file packages the restriction as a continuous linear map
`Distribution.restrictCLM`, which, like `TestFunction.monoCLM`, is zero when `Ω'` is not contained
in `Ω`. Restriction is what makes distributions a sheaf on open sets; the gluing half of the sheaf
property is `Distribution.existsUnique_gluing`.

## Main declarations

* `Distribution.restrictCLM`: the restriction `T|_{Ω'}`, with `Distribution.restrictCLM_apply`.
* `Distribution.restrictCLM_self`, `Distribution.restrictCLM_restrictCLM`: restriction to `Ω`
  itself is the identity, and restrictions compose.
* `Distribution.restrictCLM_smul`: restriction commutes with scalars acting on the values, such
  as complex scalars on complex-valued distributions.
* `Distribution.restrictCLM_smulLeftCLM`, `Distribution.restrictCLM_smulLeftCLMOfContDiffOn`,
  `Distribution.mapCLM_restrictCLM`: restriction commutes with multiplication by smooth functions,
  also by functions smooth on `Ω` only, and with continuous linear maps of the values.
* `Distribution.restrictCLM_cutoffCLM_of_eqOn_one`: the distribution `φ ↦ T (g φ)` agrees with
  `T` on an open set where `g = 1`.
* `Distribution.complexPairing_restrictCLM`: the pairing of `T|_{Ω'}` with a complex test function.
* `Distribution.exists_opens_le_mem_restrictCLM_eq_zero_of_notMem_dsupport`: a distribution
  restricts to zero on a neighbourhood of each point outside its support.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §2.2.
-/

public section

noncomputable section

open Complex Set TopologicalSpace
open scoped Distributions

namespace Distribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω Ω' Ω'' : Opens E} {n : ℕ∞}
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F]

/-- The **restriction** `T|_{Ω'}` of a distribution `T` on `Ω` to an open set `Ω'`, defined by
`T|_{Ω'} φ = T φ` for test functions `φ` on `Ω'` extended by zero. It is zero unless `Ω' ≤ Ω`. -/
def restrictCLM : 𝓓'^{n}(Ω, F) →L[ℝ] 𝓓'^{n}(Ω', F) :=
  (TestFunction.monoCLM ℝ : 𝓓^{n}(Ω', ℝ) →L[ℝ] 𝓓^{n}(Ω, ℝ)).precompCompactConvergenceCLM F

@[simp]
theorem restrictCLM_apply (T : 𝓓'^{n}(Ω, F)) (φ : 𝓓^{n}(Ω', ℝ)) :
    restrictCLM T φ = T (TestFunction.monoCLM ℝ φ) :=
  (rfl)

/-- Restricting a distribution on `Ω` to `Ω` itself does nothing. -/
@[simp]
theorem restrictCLM_self (T : 𝓓'^{n}(Ω, F)) : (restrictCLM T : 𝓓'^{n}(Ω, F)) = T := by
  ext φ
  rw [restrictCLM_apply]
  congr 1
  ext x
  simp

/-- The complex-linear extension of `T|_{Ω'}` pairs it with a complex test function `ψ` on `Ω'`
as `T` with the extension of `ψ` by zero. -/
@[simp]
theorem complexPairing_restrictCLM (T : 𝓓'^{n}(Ω, ℂ)) (ψ : 𝓓^{n}(Ω', ℂ)) :
    (restrictCLM T).complexPairing ψ = T.complexPairing (TestFunction.monoCLM ℝ ψ) := by
  simp [complexPairing_apply, TestFunction.postcompCLM_monoCLM]

end Distribution
