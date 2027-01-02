module

public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Cohomology.Basic
public import ComplexGeometry.LineBundle.Curvature.Positive
public import ComplexGeometry.LineBundle.Sheaf.LocalFrames
public import ComplexGeometry.Manifold.Hermitian.BundleLaplacian
public import ComplexGeometry.Sheaf.HolomorphicForm.Coefficients
import ComplexGeometry.Manifold.Hermitian.BundleHarmonic
import ComplexGeometry.Manifold.Hermitian.LineMetricInternal
import ComplexGeometry.Manifold.Hermitian.OfForm
import ComplexGeometry.Sheaf.HolomorphicForm.CanonicalCoefficients

/-!
# The vanishing theorems of Kodaira and of Akizuki and Nakano

Let `L` be a holomorphic line bundle on a compact Hausdorff complex manifold of dimension `n`, with
a metric of positive curvature. Then `H^q(X, Ω^p ⊗ L) = 0` for `p + q > n`. In particular
`H^q(X, K ⊗ L) = 0` for `q > 0`.

No Kähler metric is assumed. The curvature form is the fundamental form of one. For that metric
the curvature operator `[iΘ, Λ]` is multiplication by `p + q - n`, so harmonic forms with values in
`L` are zero. The manifold may be empty or disconnected, and its dimension may be zero.
-/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ComplexGeometry ComplexGeometry.ANNSComparison TopologicalSpace
open ComplexGeometry.SurfaceAnalysis.Curvature
open ANNS.ChapterIII.ComplexGeometry HolBundle.Presentation
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace ComplexGeometry

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {ι : Type*} {L : LineCocycle E M ι}

/-- The metric of a weight `u` as a metric on the bundle used for forms with values in `L`. In the
frame of an index `i` the square of the norm of a vector with coefficient `c` is
`exp (2 u_i) * ‖c‖ ^ 2`. -/
def SurfaceAnalysis.Curvature.Weight.bundleMetric (a : Weight L) :
    BundleMetric E M L.moduleSheaf L.hasLocalFrames := LineCurvature.recoveredMetric a

variable [T2Space M] (a : Weight L)

namespace HermitianMetric

/-- If the curvature form of the metric on `L` is the fundamental form of `g`, then the curvature
operator `[iΘ, Λ]` is multiplication by `p + q - n` on forms of type `(p, q)` with values in `L`. -/
theorem bundleCurvatureOperator_eq_smul (g : HermitianMetric E M) (hg : g.fundamentalForm = a.form)
    (p q : ℕ) : g.bundleCurvatureOperator L.hasLocalFrames a.bundleMetric p q =
      ((p : ℂ) + q - Module.finrank ℂ E) • LinearMap.id :=
  LinearMap.ext fun v ↦ LineCurvature.curvatureA_eq_smul _ g (fun y ↦
    ⟨_, LineCurvature.recoveredFrame L y, L.mem_domain y, fun v w ↦
      (LineCurvature.realize_recoveredMetric a y v w).trans (by rw [hg])⟩) v

/-- Suppose that the curvature form of the metric on `L` is the fundamental form of `g`. On a compact
Hausdorff manifold of dimension `n` there are no nonzero harmonic forms of type `(p, q)` with values
in `L` if `p + q > n`. -/
theorem bundleHarmonicForms_eq_bot [CompactSpace M] (g : HermitianMetric E M)
    (hg : g.fundamentalForm = a.form) {p q : ℕ} (hpq : Module.finrank ℂ E < p + q) :
    g.bundleHarmonicForms L.hasLocalFrames a.bundleMetric p q = ⊥ := by
  have hk : g.IsKahler := by
    rw [IsKahler, hg]
    exact Subtype.ext ((TauCeti.mextDerivₗ_apply _ _ _).trans
      ((TauCeti.mem_closedForms _ _).mp a.closed))
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hc : (0 : ℝ) < (p : ℝ) + q - Module.finrank ℂ E := by
    have h : (Module.finrank ℂ E : ℝ) < (p + q : ℕ) := by exact_mod_cast hpq
    push_cast at h
    exact sub_pos.mpr h
  refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ LineCurvature.harmonic_eq_zero _ g hk hc ?_ hv
  refine (LinearMap.congr_fun (g.bundleCurvatureOperator_eq_smul a hg p q) v).trans ?_
  push_cast
  rfl

end HermitianMetric

/-- **The vanishing theorem of Akizuki and Nakano.** Let `L` be a holomorphic line bundle with a
metric of positive curvature on a compact Hausdorff complex manifold of dimension `n`. Then
`H^q(X, Ω^p ⊗ L) = 0` for `p + q > n`. See Demailly, *Complex analytic and differential geometry*,
VII (3.3) a), and Huybrechts, *Complex Geometry*, Proposition 5.2.2. The model and the manifold lie
in `Type` for the sheaf of holomorphic forms. -/
theorem nakano_vanishing [CompactSpace M] (ha : a.IsPositive) {p q : ℕ}
    (hpq : Module.finrank ℂ E < p + q) :
    Subsingleton (moduleCohomology (HolomorphicForm.coefficientSheaf p L.moduleSheaf) q) := by
  obtain ⟨g, hg, -⟩ := HermitianMetric.exists_isKahler_of_weight a ha
  have : Subsingleton (g.bundleHarmonicForms L.hasLocalFrames a.bundleMetric p q) := by
    rw [g.bundleHarmonicForms_eq_bot a hg hpq]
    infer_instance
  exact (g.bundleHarmonicEquiv L.hasLocalFrames a.bundleMetric p q).symm.injective.subsingleton

/-- **Kodaira vanishing.** Let `L` be a holomorphic line bundle with a metric of positive curvature on
a compact Hausdorff complex manifold. Then `H^q(X, K ⊗ L) = 0` for `q > 0`. This is the case `p = n`
of `nakano_vanishing`, where the sources are given. The model and the manifold lie in `Type` as
there. -/
theorem kodaira_vanishing [CompactSpace M] (ha : a.IsPositive) {q : ℕ} (hq : 0 < q) :
    Subsingleton (((canonicalLine E M).tensor L).cohomology q) := by
  have := nakano_vanishing a ha (p := Module.finrank ℂ E) (q := q) (by omega)
  exact (moduleCohomologyEquiv q
    (HolomorphicForm.coefficientLineIso (Module.finBasis ℂ E) L)).symm.injective.subsingleton

end ComplexGeometry
