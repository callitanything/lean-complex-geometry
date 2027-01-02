module

public import ComplexGeometry.Manifold.Topology.ComplexDuality
public import ComplexGeometryHRR.ChartOrientationSign
public import ComplexGeometryHRR.CompactIntegration
public import ComplexGeometryHRR.ScaleIntegration
public import ComplexGeometryHRR.EvenReindex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import AtiyahSinger.Topology.CompactManifoldPairing

@[expose] public section

/-!
# The fundamental classes of the index library and of TauCeti

On a compact complex manifold the integral of the index library is the evaluation on TauCeti's
fundamental class times the common sign of the two generators of local homology.
-/

noncomputable section
namespace IndexInterop

open CategoryTheory AtiyahSinger TauCeti Module TopologicalSpace
open ComplexGeometry ComplexGeometry.Singular
open scoped ContDiff Manifold TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {r : ℕ} (d : finrank ℂ E = r + 1)

/-- The complex orientation of the model space, indexed by the real dimension. -/
def modelOrientation : Orientation ℝ E (Fin (2 * r + 2)) :=
  Orientation.reindex ℝ E (finCongr (by rw [d]; ring)) (complexOrientation E)

/-- A positive real linear chart reads TauCeti's local orientation as its chosen generator. -/
theorem modelChart_complexFundamentalOrientation (x : X)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * r + 1 + 1)))
    (hL : Orientation.map (Fin (2 * r + 2)) L.toLinearEquiv (modelOrientation d) =
      (signBasis (2 * r + 1)).orientation)
    (φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (2 * r + 1 + 1))))
    (hφ : φ = (chartAt E x).transHomeomorph L.toHomeomorph) (hx : x ∈ φ.source) :
    localHomologyMap (singularCoefficient ℤ) (modelChart φ x) (modelChart_zero φ hx) (2 * r + 1 + 1)
      ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hx⟩
        (2 * r + 1 + 1)).symm (complexFundamentalOrientation X (r := r) d x)).val =
          (signGenerator (2 * r + 1)).val := by
  let W := EuclideanSpace ℝ (Fin (2 * r + 1 + 1))
  have hE : finrank ℝ E = 2 * r + 1 + 1 := real_dimension_of_complex (r := r) d
  have hχ : (chartAt E x).transHomeomorph (𝓘(ℝ, E).toHomeomorph.trans L.toHomeomorph) = φ := by
    rw [hφ]
    exact congrArg (chartAt E x).transHomeomorph (Homeomorph.ext fun _ ↦ rfl)
  let o := (complexManifoldOrientation E X).reindex
    (finCongr (show 2 * finrank ℂ E = 2 * r + 1 + 1 by rw [d]; ring))
  have ho : o.orientationAt x = modelOrientation d := by
    dsimp only [o]
    rw [Manifold.Orientation.orientationAt_reindex,
      orientationAt_complexManifoldOrientation_eq_complexOrientation]
    rfl
  have hu : complexFundamentalOrientation X (r := r) d x =
      φ.localOrientationOfOrientedChart (n := 2 * r + 1) hx (signBasis (2 * r + 1)).orientation
        (finrank_signModel _) := by
    subst hχ
    rw [complexFundamentalOrientation, Manifold.Orientation.toHomologicalOrientation_apply, ← hL]
    exact localOrientationOfManifoldOrientation_eq_localOrientationOfOrientedChart_transHomeomorph
      (n := 2 * r + 1) o hE x ho L (finrank_signModel _) hx
  rw [hu]
  have hσ : ((ContinuousMap.ofClass (ContinuousLinearEquiv.refl ℝ W : W →L[ℝ] W)).comp
      ((⟨fun y => y - φ x, by fun_prop⟩ : C(W, W)).comp φ.sourceRestrict)) = modelChart φ x :=
    ContinuousMap.ext fun y => congrArg (fun w => w - φ x) (φ.sourceRestrict_apply y)
  have h := φ.localHomologyMap_chart_localOrientationOfOrientedChart (n := 2 * r + 1) hx
    (ContinuousLinearEquiv.refl ℝ W) (signBasis (2 * r + 1)).orientation (finrank_signModel _)
      (finrank_signModel _) (by rw [hσ]; exact modelChart_zero φ hx)
  have hi : (ContinuousLinearEquiv.refl ℝ W).toLinearEquiv = LinearEquiv.refl ℝ W := rfl
  rw [hi, Orientation.map_refl, Equiv.refl_apply] at h
  have hz : ((ContinuousMap.ofClass (ContinuousLinearEquiv.refl ℝ W : W →L[ℝ] W)).comp
      ((⟨fun y => y - φ x, by fun_prop⟩ : C(W, W)).comp φ.sourceRestrict)) ⁻¹' {0} ⊆
        {⟨x, hx⟩} := by
    rw [hσ]
    exact modelChart_zero φ hx
  exact (ConcreteCategory.congr_hom
    (localHomologyMap_congr (singularCoefficient ℤ) hσ hz (2 * r + 1 + 1)) _).symm.trans h

variable [CompactSpace X]

/-- The integral for an orientation that is positive in the charts of a complex manifold. The
degree `K` is a variable, because the two libraries write the real dimension differently. -/
theorem integral_eq_orientationSign {K : ℕ} (hK : K = 2 * r + 2)
    [ChartedSpace (EuclideanSpace ℝ (Fin K)) X] [SecondCountableTopology X]
    (O : AtiyahSinger.HomologicalOrientation K X)
    (φ : X → OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin K))) (hx : ∀ x, x ∈ (φ x).source)
    (hO : ∀ x, localHomologyChartEquiv (φ x) x (hx x) K (O.localGenerator x 1) =
      euclideanLocalOrientationCycle K (φ x x))
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin K))
    (hφ : ∀ x, φ x = (chartAt E x).transHomeomorph L.toHomeomorph)
    (hL : Orientation.map (Fin K) L.toLinearEquiv
      (Orientation.reindex ℝ E (finCongr (by rw [d, hK]; ring)) (complexOrientation E)) =
        (EuclideanSpace.basisFun (Fin K) ℝ).toBasis.orientation)
    (a : singularCohomology ℚ X K) :
    compactManifoldCohomologyIntegral O a = (orientationSign (2 * r + 1) : ℚ) *
      pairing ℚ (2 * r + 2) (ordinaryDegree hK a)
        (singularHomologyRationalization X (2 * r + 2)
          ((complexFundamentalOrientation X (r := r) d).fundamentalClass
            (real_dimension_of_complex (r := r) d))) := by
  subst hK
  let o := complexFundamentalOrientation X (r := r) d
  let hE := real_dimension_of_complex (r := r) d
  refine (manifold_integral_scale O (asOrientation o hE) (orientationSign (2 * r + 1))
    (fun x ↦ ?_) a).trans (congrArg _ (integral_pairing o hE a))
  exact chart_orientationSign (φ x) (hx x) _ _ (hO x) (o x) (asGenerator_one o hE x)
    (modelChart_complexFundamentalOrientation d x L hL (φ x) (hφ x) (hx x))

end IndexInterop
