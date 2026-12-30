/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
Modified for lean-complex-geometry. Use the principal polynomial in the base
formula, with the measure and quantization presentation constructed internally.
-/
module

public import AtiyahSinger.Analysis.BaseCohomologicalIndexTheorem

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

/-- The compactly supported class over the cotangent bundle. -/
def polynomialClass (P : DifferentialOperator (n := n) (r := r) (q := q) E F m)
    (hi : P.IsElliptic) :
    CompactSupportKZero (CotangentTotalSpace (n := n) (M := M)) :=
  AtiyahSinger.symbolKClass P.principalSymbolFunction
    P.isSmoothOffZeroGlobalSymbol_principalSymbolFunction.continuous
    (P.isElliptic_iff_isEllipticGlobalSymbol.mp hi)

/-- The manifold, its orientation and metric, and the two bundles are unchanged. -/
theorem index_of_polynomial
    (O : HomologicalOrientation n M) (g : SmoothTangentMetric (n := n) (M := M))
    (hV : letI := complexificationTopology V T
      ContinuousHermitianMetric (fun x : M ↦ ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, V) x))
    (P : DifferentialOperator (n := n) (r := r) (q := q) E F m) (hi : P.IsElliptic) :
    ((P.analyticIndex hi : ℤ) : ℚ) =
      (-1 : ℚ) ^ (n * (n + 1) / 2) * compactManifoldCohomologyIntegral O
        (baseIndexCharacteristicClass O g hV
          ((tangentCotangentKZeroEquiv g).symm (polynomialClass P hi))) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ := exists_smoothPositiveMeasure (n := n) (M := M)
  let := hμ
  obtain ⟨R⟩ := nonempty_quantizationPresentation (n := n) (r := r) (q := q) (E := E) (F := F)
  rw [P.index_eq_base_characteristic_number O g hV μ R hi, P.symbolKClass_eq_principalSymbol]
  rfl


end IndexInterop
