/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
/- Adapted from `AtiyahSinger/Topology/ThomNaturality.lean`, the contraction
and symbol calculations, Lean-Atiyah-Singer 687bb244144ef6153199ae953fc63610221267e4,
Apache 2.0. The present statements isolate the purely algebraic naturality. -/
module

public import ComplexGeometryHRR.MetricNormalParity
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
public import AtiyahSinger.Algebra.ExteriorParity

@[expose] public section

noncomputable section
namespace IndexInterop
open AtiyahSinger ExteriorAlgebra

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]

theorem exterior_contract_natural (f : A →ₗ[ℂ] B) (c : Module.Dual ℂ B)
    (a : ExteriorAlgebra ℂ A) :
    CliffordAlgebra.contractLeft c (ExteriorAlgebra.map f a) =
      ExteriorAlgebra.map f (CliffordAlgebra.contractLeft (c.comp f) a) := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap r => simp only [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap, map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | ι_mul w a ha =>
    rw [map_mul, ExteriorAlgebra.map_apply_ι, CliffordAlgebra.contractLeft_ι_mul,
      CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul,
      ExteriorAlgebra.map_apply_ι, ha]
    rfl

theorem exterior_clifford_natural (f : A →ₗ[ℂ] B)
    (hf : ∀ v w, inner ℂ (f v) (f w) = inner ℂ v w) (v : A) (a : ExteriorAlgebra ℂ A) :
    ExteriorAlgebra.map f (cliffordSymbol v a) = cliffordSymbol (f v) (ExteriorAlgebra.map f a) := by
  have hc : (innerₛₗ ℂ (f v)).comp f = innerₛₗ ℂ v := by
    ext w
    exact hf v w
  change ExteriorAlgebra.map f (ExteriorAlgebra.ι ℂ v * a -
    CliffordAlgebra.contractLeft (innerₛₗ ℂ v) a) =
      ExteriorAlgebra.ι ℂ (f v) * ExteriorAlgebra.map f a -
        CliffordAlgebra.contractLeft (innerₛₗ ℂ (f v)) (ExteriorAlgebra.map f a)
  rw [map_sub, map_mul, ExteriorAlgebra.map_apply_ι, exterior_contract_natural, hc]

theorem exterior_cliffordParity_natural (f : A →ₗ[ℂ] B)
    (hf : ∀ v w, inner ℂ (f v) (f w) = inner ℂ v w)
    (δ : ZMod 2) (v : A) (a : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ A) δ) :
    ExteriorAlgebra.map f (cliffordSymbolParity v δ a).val =
      cliffordSymbol (f v) (ExteriorAlgebra.map f a.val) :=
  exterior_clifford_natural f hf v a.val
