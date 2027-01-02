module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Dolbeault
public import ComplexGeometry.Sheaf.Comparison.ANNS.InternalHom.Twist
public import ComplexGeometry.LineBundle.Cohomology.Basic
public import ANNS.ChapterIII.OmegaDolbeault
public import ANNS.ChapterIII.SerreSheafCoefficients
public import ComplexGeometry.Sheaf.Comparison.ANNS.LineBundles
import ANNS.ChapterIII.ExcessDolbeault

/-!
# Dolbeault cohomology in every bidegree and module cohomology

The coefficients are a module sheaf together with an isomorphism to the
sheaf of holomorphic p-forms with values in the bundle. All comparison maps
go from Dolbeault classes to sheaf cohomology.

In a coordinate display the operator multiplies by the covectors of type
`(0,1)` on the left and differentiates the coefficients by
`(1/2)(∂/∂x + i ∂/∂y)`. See `derive` and `partialOp` in the imported library.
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
variable {r s p : ℕ} (B : HolBundle.Object (coordinateAtlas E M e) r)
variable (W : SheafOfModules.{0} (holomorphicStructureSheaf E M))

/-- Dolbeault classes of type `(p,q)` with values in `B` are the cohomology
of `W` in degree `q`, when `W` is the section sheaf of `F`. The encoding
identifies the fibers of `F` with the `B`-valued forms of type `(p,0)`.
Consequently holomorphic sections of `F` are the kernel of the Dolbeault
operator, by `Encoding.kernelEquiv`. -/
def encodedEquiv {F : HolBundle.Object (coordinateAtlas E M e) s}
    (C : B.data.Encoding F.data p) (i : changeBase E M e W ≅ F.sheaf) (q : ℕ) :
    Dolbeault.Dol B.data p q ≃ₗ[ℂ] moduleCohomology W q :=
  (Serre.comparison (pure E M e) C i q).trans (SerreDuality.groupComparison E M e W q)

/-- For `p = 0` and every `q`, reading functions gives the existing
comparison. This concerns `functionEncoding`, not the encoding by
holomorphic forms used in `formDolbeaultEquiv`. With these coefficients
the two maps agree by `formDolbeaultEquiv_function`. -/
theorem encodedEquiv_function (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
    (hf : HolomorphicModule.HasLocalFrames N r) (q : ℕ) :
    encodedEquiv E M e (framedBundle E M e N hf) N
      (framedBundle E M e N hf).data.functionEncoding (framedBundleIso E M e N hf) q =
        dolbeaultEquiv E M e N hf q := rfl

/-- An identification of `W` with the sheaf of holomorphic `p`-forms with
values in `B`. It is an input, and the comparison maps depend on it. -/
abbrev FormCoefficients (p : ℕ) :=
  changeBase E M e W ≅ Tangent.omegaWith (pure E M e) p B

variable {B W} in
/-- Send a class of forms of type `(p,q)` to the cohomology of `W`,
identified by `i` with the sheaf of holomorphic `p`-forms. -/
def formDolbeaultEquiv (i : FormCoefficients E M e B W p) (q : ℕ) :
    Dolbeault.Dol B.data p q ≃ₗ[ℂ] moduleCohomology W q :=
  encodedEquiv E M e B W (Tangent.omegaEncoding (pure E M e) p B) i q

variable {B W} in
include e in
set_option backward.isDefEq.respectTransparency false in
/-- The cohomology of holomorphic `p`-forms with values in a bundle is
finite-dimensional. -/
theorem FormCoefficients.finiteDimensional_cohomology (i : FormCoefficients E M e B W p) (q : ℕ) :
    FiniteDimensional ℂ (moduleCohomology W q) := by
  have := Serre.comparison_finite (pure E M e) (Tangent.omegaEncoding (pure E M e) p B) i q
  exact Module.Finite.equiv (SerreDuality.groupComparison E M e W q)

variable {B W} in
include e in
/-- The cohomology vanishes when either degree exceeds the dimension. -/
theorem FormCoefficients.subsingleton_cohomology (i : FormCoefficients E M e B W p) {q : ℕ}
    (h : n < p ∨ n < q) : Subsingleton (moduleCohomology W q) := by
  have := Hodge.dol_excess (P := B.data) (pure E M e) h
  exact (formDolbeaultEquiv E M e i q).symm.injective.subsingleton

omit [T2Space M] [CompactSpace M] in
/-- A locally framed module supplies its own coefficients for `p = 0`. -/
def functionFormCoefficients (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
    (hf : HolomorphicModule.HasLocalFrames N r) :
    FormCoefficients E M e (framedBundle E M e N hf) N 0 :=
  framedBundleIso E M e N hf ≪≫ (Tangent.omegaWithZero (pure E M e) (framedBundle E M e N hf)).symm

omit [T2Space M] [CompactSpace M] in
/-- For scalar forms the canonical line supplies the coefficients in top
holomorphic degree. The identification uses the coordinates of `e`, and a
change of `e` multiplies it by a determinant. -/
def canonicalFormCoefficients :
    FormCoefficients E M e (HolBundle.Line.trivial (coordinateAtlas E M e))
      (canonicalLine E M).moduleSheaf n :=
  (canonicalIso E M e).symm ≪≫ (Tangent.omegaTrivial (pure E M e) n).symm

omit [T2Space M] [CompactSpace M] in
/-- Homomorphisms from `L` to the canonical line are the forms of type
`(n,0)` with values in the dual of `L`. As for the canonical line, the
identification uses the coordinates of `e`. -/
def homCanonicalFormCoefficients {ι : Type*} (L : LineCocycle E M ι) :
    FormCoefficients E M e (HolBundle.Presentation.Dual.bundle (bundle E M e L).data)
      (L.homLine (canonicalLine E M)).moduleSheaf n :=
  (SheafMatch.twistIso E M e L).symm ≪≫ Serre.twistSheaf (pure E M e) (bundleIso E M e L)

/-- Classes of scalar forms of type `(n,q)` on a manifold of dimension `n`. -/
def canonicalDolbeaultEquiv (q : ℕ) :
    presentationDolbeaultCohomology (HolBundle.Line.trivial (coordinateAtlas E M e)).data n q ≃ₗ[ℂ]
      (canonicalLine E M).cohomology q :=
  formDolbeaultEquiv E M e (canonicalFormCoefficients E M e) q

end ComplexGeometry.ANNSComparison
