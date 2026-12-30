/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
Modified for lean-complex-geometry. Use the actual differential symbol
triple and compose its target with the constant automorphism given by -i.
-/
module

public import ComplexGeometryHRR.IntrinsicBase
public import AtiyahSinger.Topology.ScalarSupportHomotopy
public import AtiyahSinger.Topology.SupportTripleTransport

@[expose] public section

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle MeasureTheory Bundle
open scoped Manifold ContDiff TensorProduct
attribute [local instance] t2Space_cotangent locallyCompactSpace_cotangent
  t2Space_fiberBundleTotal locallyCompactSpace_fiberBundleTotal

variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M]

local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "T" => (TangentSpace 𝓘(ℝ, V) : M → Type)

variable {r q : ℕ} {E F : M → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin q)) F]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F]
  [IsSmoothComplexBundle (n := n) (r := r) E]
  [IsSmoothComplexBundle (n := n) (r := q) F]
  {m : ℕ}

attribute [local instance] isFiniteRank_pullback
variable (P : DifferentialOperator (n := n) (r := r) (q := q) E F m) (hi : P.IsElliptic)

local notation "p" => (cotangentProjection (n := n) (M := M) : _ → M)
local notation "K" => cotangentZeroSet (n := n) (M := M)
local notation "σ" => P.principalSymbolFunction
local notation "ha" => P.isSmoothOffZeroGlobalSymbol_principalSymbolFunction.continuous
local notation "he" => P.isElliptic_iff_isEllipticGlobalSymbol.mp hi
local notation "phase" => Iso.scalar (p *ᵖ F)
  (ContinuousMap.const _ (-Complex.I)) (fun _ ↦ neg_ne_zero.mpr Complex.I_ne_zero)

/-- Remove i by an automorphism of the entire target, including at zero. -/
def commutator_boundary :
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    RelativeTriple (p *ᵖ E) (p *ᵖ F) Kᶜ := by
  letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
  letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin q)) F
  exact ((ellipticSymbolTriple σ ha he).congr (Iso.refl _) phase).boundary

theorem commutator_boundary_apply (z : PuncturedCotangentBundle (n := n) (M := M))
    (v : E z.val.proj) :
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    (commutator_boundary P hi).linearEquiv z v =
      -Complex.I • P.principalSymbol z.val.proj z.val.snd v := by
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
  exact congrArg (fun y : F z.val.proj ↦ -Complex.I • y)
    (ellipticSymbolTriple_boundary_apply σ ha he z v)

/-- The resulting triple still represents the differential symbol in compactly supported K-theory. -/
theorem commutator_boundary_class :
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin r)) E
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin q)) F
    (CompactSupportTriple.mk K isCompact_cotangentZeroSet
      (commutator_boundary P hi)).compactSupportClass = polynomialClass P hi := by
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin r)) E
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin q)) F
  exact (ellipticSymbolTriple σ ha he).compactSupportClass_congr (Iso.refl _) phase


end IndexInterop
