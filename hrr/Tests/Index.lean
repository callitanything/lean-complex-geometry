/-
The four-dimensional example specializes the hypotheses of
AtiyahSinger/Analysis/BaseCohomologicalIndexTheorem.lean,
Lean-Atiyah-Singer, revision 687bb244144ef6153199ae953fc63610221267e4.
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in vendor/LICENSE.
Authors: Alpha Squared Labs, Codex
Modified for lean-complex-geometry. Check the sign and the original principal symbol.
-/
import AtiyahSinger.Analysis.BaseCohomologicalIndexTheorem
import AtiyahSinger.Topology.ExteriorParityThomClass
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let roots := [`AtiyahSinger]
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if roots.any (·.isPrefixOf mod) then
      for decl in data.constNames do
        let axioms ← collectAxioms decl
        for dep in axioms do
          unless permitted.contains dep do
            throwError "{decl} from {mod} depends on unexpected axiom {dep}"
      IO.println s!"checked-module {mod} {data.constNames.size}"

#check AtiyahSinger.PrincipalPseudodifferentialLocalization.exists_associated_gradedKernelIndexRealization
#print axioms AtiyahSinger.PrincipalPseudodifferentialLocalization.exists_associated_gradedKernelIndexRealization
#check AtiyahSinger.analyticIndex_associatedSphereTwistedProduct_of_pos
#print axioms AtiyahSinger.analyticIndex_associatedSphereTwistedProduct_of_pos
#check AtiyahSinger.analyticIndex_associatedSphereTwistedProduct
#print axioms AtiyahSinger.analyticIndex_associatedSphereTwistedProduct
#check AtiyahSinger.compactManifoldCohomologyIntegral
#print axioms AtiyahSinger.compactManifoldCohomologyIntegral
#check AtiyahSinger.DifferentialOperator.index_eq_base_characteristic_number
#print axioms AtiyahSinger.DifferentialOperator.index_eq_base_characteristic_number
#check AtiyahSinger.AtlasPseudodifferentialOperator.index_eq_base_characteristic_number
#print axioms AtiyahSinger.AtlasPseudodifferentialOperator.index_eq_base_characteristic_number
#check AtiyahSinger.ComplexBundle.ContinuousHermitianMetric.complexThomDefectComponent_eq_inverseTodd
#print axioms AtiyahSinger.ComplexBundle.ContinuousHermitianMetric.complexThomDefectComponent_eq_inverseTodd
#check AtiyahSinger.ComplexBundle.ContinuousHermitianMetric.fiberIntegral_chernCharacter_supportedThom
#print axioms AtiyahSinger.ComplexBundle.ContinuousHermitianMetric.fiberIntegral_chernCharacter_supportedThom
#check AtiyahSinger.ComplexBundle.compactSupportClass_exteriorParity
#print axioms AtiyahSinger.ComplexBundle.compactSupportClass_exteriorParity
#check AtiyahSinger.ComplexBundle.CompactSupportTriple.compactSupportClass_eq_neg_of_comp_neg_scalar
#print axioms AtiyahSinger.ComplexBundle.CompactSupportTriple.compactSupportClass_eq_neg_of_comp_neg_scalar

/-!
In real dimension four the sign in the base formula is positive.
The operator, its symbol and the ellipticity proof are the same on both sides.
The hypotheses below follow the differential-operator theorem in
AtiyahSinger/Analysis/BaseCohomologicalIndexTheorem.lean.
-/

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle MeasureTheory
open scoped ContDiff Manifold TensorProduct

section

local notation "W" => EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M]
  {r q : ℕ} {E F : M → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E] [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  [FiberBundle (EuclideanSpace ℂ (Fin q)) F] [VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F]
  [IsSmoothComplexBundle (n := 4) (r := r) E] [IsSmoothComplexBundle (n := 4) (r := q) F]

local notation "T" => (TangentSpace 𝓘(ℝ, W) : M → Type)

example (o : HomologicalOrientation 4 M) (g : SmoothTangentMetric (n := 4) (M := M))
    (h : letI := complexificationTopology W T
      ContinuousHermitianMetric (fun x : M ↦ ℂ ⊗[ℝ] T x))
    (μ : Measure M) [IsSmoothPositiveMeasure (n := 4) μ]
    {m : ℕ} (D : DifferentialOperator (n := 4) (r := r) (q := q) E F m)
    (R : QuantizationPresentation (n := 4) (r := r) (q := q) E F)
    (e : D.IsElliptic) :
    ((D.analyticIndex e : ℤ) : ℚ) = compactManifoldCohomologyIntegral o
      (baseIndexCharacteristicClass o g h ((tangentCotangentKZeroEquiv g).symm
        (D.symbolKClass μ R e))) := by
  have sign : (-1 : ℚ) ^ (4 * (4 + 1) / 2 : ℕ) = 1 := by norm_num
  simpa only [sign, one_mul] using D.index_eq_base_characteristic_number o g h μ R e

end
