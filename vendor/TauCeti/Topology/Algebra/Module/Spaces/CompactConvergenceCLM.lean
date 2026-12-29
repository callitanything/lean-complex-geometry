/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Algebra/Module/Spaces/CompactConvergenceCLM.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Algebra.Module.Spaces.CompactConvergenceCLM
import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars

/-!
# Compact convergence: evaluation of compositions and scalars acting on the codomain

The native pre/postcomposition operators preserve the topology of uniform convergence on compact
sets. Their generated application rules return a continuous semilinear map through a native type
copy; the pointwise rules here evaluate that map without unfolding those copies at call sites.
They are intended for explicit rewriting: the generated map-valued rules fire first under `simp`.

Mathlib makes `E →SL_c[σ] F` a topological vector space over the field `𝕜₂` of `F` for which the
maps are semilinear (`CompactConvergenceCLM.continuousSMul`). Scalars of any other normed field
`𝕜` acting continuously on `F`, and commuting with `𝕜₂`, act continuously as well
(`CompactConvergenceCLM.instContinuousSMul`), since a continuous map sends a compact set to a
compact, hence bounded, set. For instance the complex distributions `𝓓'(Ω, ℂ)`, which are real
linear maps on real test functions, form a complex topological vector space.
-/

public section

open scoped CompactConvergenceCLM

namespace ContinuousLinearMap

variable {𝕜₁ 𝕜₂ 𝕜₃ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] [NormedField 𝕜₃]
  {σ : 𝕜₁ →+* 𝕜₂} {τ : 𝕜₂ →+* 𝕜₃} {ρ : 𝕜₁ →+* 𝕜₃} [RingHomCompTriple σ τ ρ]
  {E F G : Type*} [AddCommGroup E] [Module 𝕜₁ E] [AddCommGroup F] [Module 𝕜₂ F]
  [AddCommGroup G] [Module 𝕜₃ G] [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [ContinuousConstSMul 𝕜₃ G]

/-- Native compact-convergence precomposition evaluates by ordinary function composition. -/
theorem precompCompactConvergenceCLM_apply_apply
    (L : E →SL[σ] F) (f : F →SL_c[τ] G) (x : E) :
    (L.precompCompactConvergenceCLM G f) x = f (L x) := by
  rw [precompCompactConvergenceCLM_apply]
  -- The generated rule returns composition through the native uniform-convergence type copy.
  rfl

end ContinuousLinearMap

namespace CompactConvergenceCLM

variable {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂}
  {E F : Type*} [AddCommGroup E] [Module 𝕜₁ E] [TopologicalSpace E] [AddCommGroup F]
  [Module 𝕜₂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  (𝕜 : Type*) [NormedField 𝕜] [Module 𝕜 F] [SMulCommClass 𝕜₂ 𝕜 F] [ContinuousSMul 𝕜 F]

end CompactConvergenceCLM
