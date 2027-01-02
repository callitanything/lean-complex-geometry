module

public import ComplexGeometryHRR.CenteredChart
public import ComplexGeometryHRR.HolomorphicOrientation
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas
import ComplexGeometry.Surface.Orientation.Coordinates
import Mathlib.Data.Nat.Choose.Multinomial
public import ComplexGeometry.Manifold.Topology.ComplexDuality

@[expose] public section

/-! Compare both homological orientations at a point of a complex surface. -/

noncomputable section
open CategoryTheory AtiyahSinger TauCeti
open ComplexGeometry ComplexGeometry.Singular ComplexGeometry.ANNSComparison
open ComplexGeometry.DolbeaultRealAtlas
open scoped ContDiff Manifold
namespace IndexInterop

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] (d : Module.finrank ℂ E = 2) (e : E ≃L[ℂ] (Fin 2 → ℂ)) (x : X)

local notation "b" => pure E X e
local notation "φ" => coord b x
local notation "hx" => DolbeaultRealAtlas.mem b x

omit [T2Space X] in
theorem planeReal_coord (y : X) :
    planeReal (φ y) = modelPair (e (chartAt E x y)) := by
  change (modelPair.restrictScalars' ℝ) (toComplex 2 (φ y)) = _
  rw [ContinuousLinearEquiv.coe_restrictScalars']
  exact congrArg (fun u ↦ modelPair u)
    ((toComplex 2).apply_symm_apply ((pure E X e).coord x y))

theorem centeredChart_core :
    localHomologyMap (singularCoefficient ℤ) (centeredChart φ (x := x))
      (centeredChart_zero φ hx) 4
      (((φ).open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x,hx⟩ 4).symm
        (complexFundamentalOrientation X (r := 1) d x)).val = planeCoreOrigin.val := by
  let L := e.trans modelPair
  let H : E → ℂ × ℂ := fun u ↦ L u - L (chartAt E x x)
  have hH (u : (φ).source) : H (chartAt E x u) = centeredChart φ (x := x) u := by
    change H (chartAt E x u) = planeCenter (φ x) ((φ).sourceRestrict u)
    rw [(φ).sourceRestrict_apply]
    change L (chartAt E x u) - L (chartAt E x x) = planeReal (φ u.val - φ x)
    rw [map_sub, planeReal_coord e x, planeReal_coord e x]
    rfl
  have hu : (φ).source ⊆ (chartAt E x).source := by
    rw [DolbeaultRealAtlas.source]
    change ((chartAt E x).transHomeomorph e.toHomeomorph).source ⊆ _
    rw [OpenPartialHomeomorph.transHomeomorph_source]
  have hv : centeredChart φ (x := x) ⟨x,hx⟩ = 0 := by
    rw [← hH]
    exact sub_self _
  exact surface_localOrientation d (φ).open_source hx hu _
    (centeredChart_zero φ hx) hv hH
    (L.hasFDerivAt.sub_const (L (chartAt E x x))) L.bijective

theorem interleaved_local_surface :
    letI := DolbeaultRealAtlas.charted b
    (interleavedOrientation b).localGenerator x 1 =
      surfaceMultiplier • (asGenerator (complexFundamentalOrientation X (r := 1) d)
        (real_dimension_of_complex (r := 1) d) x 1) := by
  let := DolbeaultRealAtlas.charted b
  exact chart_multiplier φ hx _ _ (interleaved_orientation_chart b x x hx) _
    (asGenerator_one (complexFundamentalOrientation X (r := 1) d)
      (real_dimension_of_complex (r := 1) d) x) (centeredChart_core d e x)

end IndexInterop
