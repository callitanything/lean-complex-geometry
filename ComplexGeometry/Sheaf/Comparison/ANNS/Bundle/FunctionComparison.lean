module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.EncodingNaturality
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.FunctionReading
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.FormHarmonic

/-!
# The two comparisons for forms of type (0,q)

The general comparison reads coefficients as holomorphic forms. For
`p = 0`, with the coefficients `functionFormCoefficients`, it is the earlier
map, which reads coefficients as functions.
-/

@[expose] public noncomputable section

open scoped ContDiff Manifold TensorProduct
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory Opposite
open HolBundle HolBundle.Presentation ANNS.ChapterII ANNS.ChapterII.Ringed.Descent.Frame

namespace ComplexGeometry.ANNSComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
variable {r : ℕ} (hf : HolomorphicModule.HasLocalFrames N r)

/-- For coefficients identified with any bundle, the encoding by holomorphic
forms and the encoding by functions give the same map to closed forms. -/
theorem encodedSheafMap_function {B : HolBundle.Object (coordinateAtlas E M e) r}
    (j : changeBase E M e N ≅ B.sheaf) :
    (encodedSheafMap E M e (Tangent.omegaEncoding (pure E M e) 0 B)
      (j ≪≫ (Tangent.omegaWithZero (pure E M e) B).symm)).hom =
        (encodedSheafMap E M e B.data.functionEncoding j).hom := by
  simp only [encodedSheafMap,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,Functor.map_comp,
    Category.assoc]
  exact congrArg ((SheafOfModules.toSheaf _).map j.hom ≫ ·)
    (additiveIso_function_forms (pure E M e) B)

/-- For `p = 0` the general comparison with the coefficients
`functionFormCoefficients` is the earlier one, as a map. -/
theorem formDolbeaultEquiv_function (q : ℕ) :
    formDolbeaultEquiv E M e (functionFormCoefficients E M e N hf) q =
      dolbeaultEquiv E M e N hf q :=
  (encodedEquiv_congr E M e _ _ _ _
    (encodedSheafMap_function E M e N (framedBundleIso E M e N hf)) q).trans
      (encodedEquiv_function E M e N hf q)

/-- The comparison of harmonic forms agrees with the earlier one in the same way. -/
theorem formHarmonicEquiv_function (g : Fundamental.Metric (pure E M e))
    (k : (framedBundle E M e N hf).data.Metric) (q : ℕ) :
    formHarmonicEquiv E M e g k (functionFormCoefficients E M e N hf) q =
      harmonicEquiv E M e N hf g k q :=
  congrArg ((Hodge.harmonicIso g k 0 q).trans ·) (formDolbeaultEquiv_function E M e N hf q)

end ComplexGeometry.ANNSComparison
