module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.FormDolbeault
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Harmonic
public import ANNS.ChapterIII.CompactDolbeaultHodge

/-!
# Harmonic representatives in every bidegree

The base and the bundle carry arbitrary smooth Hermitian metrics, with no
Kähler condition. Harmonic forms are the kernel of `D D* + D* D`, where `D`
is the Dolbeault operator and `D*` its formal adjoint for the integrated
pairing, linear in the first variable. The star operator is complex linear
and satisfies `star v ∧ conj w = ⟨v,w⟩ vol` for `v` and `w` of the same type,
with the star on the left.
In these terms `D*` is `star ∘ D' ∘ star`, where `D'` is the part of type
`(1,0)` of the Chern connection.
-/

@[expose] public noncomputable section

open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory
open HolBundle.Presentation

namespace ComplexGeometry.ANNSComparison

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable {r s p : ℕ} {B : HolBundle.Object (coordinateAtlas E M e) r}
variable {W : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
variable (g : Fundamental.Metric (pure E M e)) (h : B.data.Metric)

/-- Harmonic forms compared through any encoding of the coefficients. -/
def encodedHarmonicEquiv {F : HolBundle.Object (coordinateAtlas E M e) s}
    (C : B.data.Encoding F.data p) (i : changeBase E M e W ≅ F.sheaf) (q : ℕ) :
    Hodge.harmonic g h p q ≃ₗ[ℂ] moduleCohomology W q :=
  (Hodge.harmonicIso g h p q).trans (encodedEquiv E M e B W C i q)

theorem encodedHarmonicEquiv_function (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
    (hf : HolomorphicModule.HasLocalFrames N r) (k : (framedBundle E M e N hf).data.Metric) (q : ℕ) :
    encodedHarmonicEquiv E M e g k (framedBundle E M e N hf).data.functionEncoding
      (framedBundleIso E M e N hf) q = harmonicEquiv E M e N hf g k q := rfl

variable (i : FormCoefficients E M e B W p)

/-- The cohomology class of a harmonic form of type `(p,q)`. -/
def formHarmonicEquiv (q : ℕ) :
    Hodge.harmonic g h p q ≃ₗ[ℂ] moduleCohomology W q :=
  encodedHarmonicEquiv E M e g h (Tangent.omegaEncoding (pure E M e) p B) i q

/-- The Dolbeault class of the form is taken before the comparison. -/
theorem formHarmonicEquiv_apply (q : ℕ) (v : Hodge.harmonic g h p q) :
    formHarmonicEquiv E M e g h i q v =
      formDolbeaultEquiv E M e i q (Hodge.harmonicToClass g h p q v) := rfl

/-- Every class has a unique harmonic representative of type `(p,q)` for the
chosen metrics. -/
theorem existsUnique_formHarmonic (q : ℕ) (u : moduleCohomology W q) :
    ∃! v, formHarmonicEquiv E M e g h i q v = u :=
  (formHarmonicEquiv E M e g h i q).bijective.existsUnique u

end ComplexGeometry.ANNSComparison
