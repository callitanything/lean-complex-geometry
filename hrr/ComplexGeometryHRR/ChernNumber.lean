module

public import ComplexGeometryHRR.StructureTodd
public import ComplexGeometryHRR.ThreefoldTodd
public import ComplexGeometryHRR.ToddFirstClass
public import ComplexGeometry.Manifold.Hermitian.ModelCoordinates
import AtiyahSinger.Geometry.CotangentSupport
public import ANNS.ChapterIII.SerreMetricExistence
public import AtiyahSinger.Topology.CompactManifoldPairing
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas

public section

/-!
# Chern numbers in the ring of even cohomology

Rational cohomology in even degrees is a commutative ring. Products of Chern classes are
written in this ring, and a characteristic number is the integral of the component of top
degree. The orientation is the one in Hirzebruch–Riemann–Roch.
-/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory
open ComplexGeometry ComplexGeometry.ANNSComparison
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped ContDiff Manifold Bundle
attribute [local instance] holTangentNorm holTangentNormedSpace
  t2Space_cotangent locallyCompactSpace_cotangent t2Space_fiberBundleTotal
  locallyCompactSpace_fiberBundleTotal t2Space_totalSpace locallyCompactSpace_totalSpace

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [hE : FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [CompactSpace X]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
local notation "W" => EuclideanSpace ℝ (Fin (n * 2))
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

/-- The integral over a compact complex manifold of the component of top degree of an even
class. It does not depend on `e`, by `evenIntegral_eq_of_coordinates`. -/
@[expose] def evenIntegralInCoordinates : SingularEvenCohomology ℚ X →ₗ[ℚ] ℚ :=
  let b := pure E X e
  letI := DolbeaultRealAtlas.charted b
  letI := DolbeaultRealAtlas.smooth b ∞
  letI := ChartedSpace.secondCountable_of_sigmaCompact W X
  (compactManifoldCohomologyIntegral (interleavedOrientation b)).comp
    ((ordinaryDegree (Nat.mul_comm n 2).symm).comp (singularEvenCohomologyComponent ℚ X n))

/-- The Todd class of weight `k` of the holomorphic tangent bundle, in the coordinates `e` and
with a chosen Hermitian metric. The class does not depend on the metric, by
`toddClassComponent_metric_independent`. -/
@[expose] def tangentTodd (k : ℕ) : SingularEvenCohomology ℚ X :=
  let b := pure E X e
  letI := b.charted
  letI := b.complex 1
  letI := modelTopology (H n) HT
  letI := isFiniteRank_model (H n) HT
  singularEvenCohomologyOf ℚ X k
    (toddClassComponent HT (tangentHermitian b (Tangent.Hermitian.choose b)) k)

/-- The rational Chern class of weight `k` of the holomorphic tangent bundle, in the coordinates
`e` and with a chosen Hermitian metric. The class does not depend on the metric, by
`globalChernClass_metric_independent`, nor on `e`, by `tangentChern_eq_of_coordinates`. -/
@[expose] def tangentChernInCoordinates (k : ℕ) : SingularEvenCohomology ℚ X :=
  let b := pure E X e
  letI := b.charted
  letI := b.complex 1
  letI := modelTopology (H n) HT
  letI := isFiniteRank_model (H n) HT
  evenChern HT (tangentHermitian b (Tangent.Hermitian.choose b)) k

/-- Integrate the top-degree component of a rational even cohomology class on a compact
Hausdorff complex manifold. The model is finite-dimensional, including in dimension zero. -/
@[expose] def evenIntegral : SingularEvenCohomology ℚ X →ₗ[ℚ] ℚ :=
  evenIntegralInCoordinates E X (modelCoordinates E)

/-- The rational Chern class of weight `k` of the holomorphic tangent bundle, viewed in the
even-degree cohomology ring of a compact Hausdorff complex manifold. -/
@[expose] def tangentChern (k : ℕ) : SingularEvenCohomology ℚ X :=
  tangentChernInCoordinates E X (modelCoordinates E) k

/-- The Chern class of weight zero of the tangent bundle is one. -/
theorem tangentChern_zeroInCoordinates : tangentChernInCoordinates E X e 0 = 1 := by
  let b := pure E X e
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let := isFiniteRank_model (H n) HT
  refine (congrArg (fun c ↦ singularEvenCohomologyOf ℚ X 0
    (singularCohomologyRationalization X 0 c)) (globalChernClass_zero HT _)).trans ?_
  rw [singularCohomologyRationalization_one]
  exact singularEvenCohomologyOf_one ℚ X

/-- The zeroth rational Chern class of the tangent bundle is the unit. -/
theorem tangentChern_zero : tangentChern E X 0 = 1 :=
  tangentChern_zeroInCoordinates E X (modelCoordinates E)

/-- The Todd classes of weight zero, one and two of the tangent bundle, with denominators
cleared. -/
theorem tangentTodd_low :
    tangentTodd E X e 0 = 1 ∧ 2 * tangentTodd E X e 1 = tangentChernInCoordinates E X e 1 ∧
      12 * tangentTodd E X e 2 = tangentChernInCoordinates E X e 1 ^ 2 + tangentChernInCoordinates E X e 2 := by
  let b := pure E X e
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let := isFiniteRank_model (H n) HT
  let g := tangentHermitian b (Tangent.Hermitian.choose b)
  refine ⟨?_, ?_, ?_⟩
  · refine (congrArg (singularEvenCohomologyOf ℚ X 0) (toddClassComponent_zero HT g)).trans ?_
    exact singularEvenCohomologyOf_one ℚ X
  · have h := congrArg (singularEvenCohomologyOf ℚ X 1) (two_smul_todd_one HT g)
    rw [map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] at h
    exact h
  · have h := congrArg (singularEvenCohomologyOf ℚ X 2) (twelve_smul_todd_two HT g)
    rw [map_nsmul, nsmul_eq_mul, Nat.cast_ofNat, map_add] at h
    refine h.trans (congrArg (· + tangentChernInCoordinates E X e 2) ?_)
    refine (singularEvenCohomologyOf_cup ℚ X 1 1 _ _).trans (pow_two _).symm

/-- The Todd class of weight three of the tangent bundle is `c₁c₂ / 24`. -/
theorem twentyFour_mul_tangentTodd_three :
    24 * tangentTodd E X e 3 = tangentChernInCoordinates E X e 1 * tangentChernInCoordinates E X e 2 := by
  let b := pure E X e
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let := isFiniteRank_model (H n) HT
  exact twentyFour_mul_todd_three HT (tangentHermitian b (Tangent.Hermitian.choose b))

/-- The Euler characteristic of the structure sheaf is the Todd number. -/
theorem structureEulerChar_eq_evenIntegral :
    (structureEulerChar E X : ℚ) = evenIntegralInCoordinates E X e (tangentTodd E X e n) := by
  refine (structure_euler_eq_todd E X e).trans ?_
  unfold evenIntegralInCoordinates tangentTodd
  simp only [LinearMap.comp_apply, singularEvenCohomologyComponent_of]

theorem evenIntegral_natCast_mul (k : ℕ) (a : SingularEvenCohomology ℚ X) :
    evenIntegralInCoordinates E X e (k * a) = k * evenIntegralInCoordinates E X e a := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

/-- On a complex threefold, `24 χ(X, O)` is the Chern number `∫ c₁c₂`. -/
theorem threefold_riemannRoch_structure (e : E ≃L[ℂ] (Fin 3 → ℂ)) :
    24 * (structureEulerChar E X : ℚ) =
      evenIntegralInCoordinates E X e (tangentChernInCoordinates E X e 1 * tangentChernInCoordinates E X e 2) := by
  rw [structureEulerChar_eq_evenIntegral E X e, ← twentyFour_mul_tangentTodd_three]
  exact (evenIntegral_natCast_mul E X e 24 _).symm


end IndexInterop
