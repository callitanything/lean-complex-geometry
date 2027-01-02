module

public import ComplexGeometry.Surface.Fibration.Period.CommonMultiple
public import ComplexGeometry.Topology.FiberBundle.Transport.PlaneMotion
public import ComplexGeometry.Surface.Fibration.Ramification.SteinEuler
public import ComplexGeometry.Fibration.LocalProduct.RegularProducts
public import ComplexGeometry.Manifold.Topology.CompactHomology
public import ComplexGeometry.Surface.Fibration.Period.FiniteMotion
public import ComplexGeometry.Surface.Classification.GeneralType
public import ComplexGeometry.Surface.Elliptic.Fibers
public import ComplexGeometry.Topology.Cohomology.Rational.RationalComparison
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Curve.Topology.CurveBetti
import ComplexGeometry.Curve.Uniformization.GenusOneUniformization
import ComplexGeometry.Surface.Classification.Table.EulerCharacteristic
import ComplexGeometry.Surface.MinimalModel.Existence
import ComplexGeometry.Surface.OneForm.Primitive.Irregularity
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
public import ComplexGeometry.Surface.MinimalModel.GeneralTypeEuler
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere

/-!
# Strict positivity of the Euler number for surfaces of general type
-/

@[expose] public noncomputable section

open Function Set Filter
open scoped Topology

namespace ComplexGeometry

open scoped Manifold ContDiff ENat TauCeti.ComplexManifold
open Module TauCeti TopologicalSpace

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] [ConnectedSpace X] in
/-- A compact connected embedded curve of positive genus has a nontrivial rational first cohomology group. -/
theorem EmbeddedAtlas.nontrivial_rationalCohomology_of_genus_pos
    {Z : Set X} (a : EmbeddedAtlas ℂ E Z)
    (hk : IsCompact Z) (hc : IsConnected Z) (hg : 0 < a.genus) :
    Nontrivial (RationalCohomology Z 1) := by
  let := a.chartedSpace
  let := a.isManifold
  let := isCompact_iff_compactSpace.mp hk
  let := isConnected_iff_connectedSpace.mp hc
  have h := firstBettiNumber_eq_two_mul_curveGenus Z
  change bettiNumber Z 1 = _ at h
  rw [bettiNumber_eq_finrank_rationalCohomology_compact ℂ Z 1] at h
  apply nontrivial_of_finrank_pos (R := ℚ)
  rw [show finrank ℚ (RationalCohomology Z 1) = 2 * curveGenus Z from Nat.cast_injective h]
  exact Nat.mul_pos (by decide) hg

/-- In irregularity one the remaining smooth family has finite action on first cohomology. -/
theorem IsMinimalSurface.eulerChar_pos_of_generalType
    (hm : IsMinimalSurface E X) (hg : IsSurfaceOfGeneralType E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    0 < eulerChar X := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  rcases le_or_gt 2 (finrank ℂ (holomorphicCohomology E X 1)) with hq | hq
  · exact SurfaceIndex.positive_of_irregularity hm hg hq
  by_contra! he
  obtain ⟨_,_,_,_,B,_,_,_,_,_,_,_,p,hp,hs,_,hc,hg',hd,_,hgen⟩ :=
    hm.exists_submersion_of_small_irregularity hg (by omega) he
  obtain ⟨L,hL,hLat,e,_⟩ := exists_curve_quotient_of_genus_one hg' (Classical.arbitrary B)
  let u : ℂ → B := e ∘ translationProjection L
  have hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ u :=
    e.contMDiff.comp (isLocalDiffeomorph_translationProjection L).contMDiff
  have hret : ∀ w : ℂ, u w = u 0 → ∀ z, u (z + w) = u z := by
    intro w hw z
    have hw' := (translationProjection_eq_iff L).mp (e.injective hw)
    rw [sub_zero] at hw'
    exact congrArg e (periodic_translationProjection L hw' z)
  let b := u 0
  have hk : IsCompact (p ⁻¹' {b}) := (isClosed_singleton.preimage hp.continuous).isCompact
  let := isCompact_iff_compactSpace.mp hk
  let := isConnected_iff_connectedSpace.mp (hc b)
  let eE : E ≃ₗ[ℂ] ℂ × ℂ := LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_prod, hm.dimension]
    simp)
  let a := regularFiberAtlas eE hp b (fun x _ ↦ hd x)
  have hgen' : 2 ≤ a.genus := hgen eE b _
  have hn := a.nontrivial_rationalCohomology_of_genus_pos hk (hc b) (by omega)
  have hprod := hasLocalProducts_of_submersion hp hp.continuous.isProperMap hs hd
  obtain ⟨T⟩ := hprod.nonempty_fiberMotion hu.continuous
  have ht := T.hasFinitePeriods_of_submersion hm.dimension hp hd hc hu hret
  exact (not_lt.mpr he) (hg.eulerChar_pos_of_finite_periods hp hs
    (fun y ↦ (hc y).isPreconnected) hd e T ht hn)

theorem MinimalModel.steps_lt_eulerChar_of_generalType (M : MinimalModel E X)
    (h : IsSurfaceOfGeneralType E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (M.steps : ℤ) < eulerChar X := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
  have hp := M.minimal.eulerChar_pos_of_generalType (M.isSurfaceOfGeneralType_iff.mpr h)
  have he := M.eulerChar_eq
  rw [topologicalEulerChar_eq_eulerChar X, topologicalEulerChar_eq_eulerChar M.Space] at he
  omega

/-- The topological Euler number is positive, including on a nonminimal surface. -/
theorem IsSurfaceOfGeneralType.eulerChar_pos (h : IsSurfaceOfGeneralType E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    0 < eulerChar X := by
  obtain ⟨M⟩ := nonempty_minimalModel (X := X) h.1.dimension
  exact lt_of_le_of_lt (Int.natCast_nonneg _) (M.steps_lt_eulerChar_of_generalType h)

end ComplexGeometry
