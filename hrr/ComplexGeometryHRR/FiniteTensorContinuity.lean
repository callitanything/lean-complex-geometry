/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
/- Adapted from `AtiyahSinger/Topology/TrivialSupportProduct.lean`,
`constantExternalTensorHom`, Lean-Atiyah-Singer 687bb244144ef6153199ae953fc63610221267e4,
Apache 2.0. The local statement isolates only the bilinear continuity step. -/
module

public import ComplexGeometryHRR.MetricDolbeaultIso
public import AtiyahSinger.Topology.BundleTensor
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

/-! Finite-dimensional linear maps out of a tensor product are jointly
continuous on pure tensors. -/
noncomputable section
namespace IndexInterop
open scoped TensorProduct

variable {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup C] [NormedSpace ℂ C]

theorem continuous_linear_tmul (L : (A ⊗[ℂ] B) →ₗ[ℂ] C) :
    Continuous (fun p : A × B ↦ L (p.1 ⊗ₜ[ℂ] p.2)) := by
  let f : A →ₗ[ℂ] B →L[ℂ] C :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (TensorProduct.curry L)
  exact (f.continuous_of_finiteDimensional.comp continuous_fst).clm_apply continuous_snd
