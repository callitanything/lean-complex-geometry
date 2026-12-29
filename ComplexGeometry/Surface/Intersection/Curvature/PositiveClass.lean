module

public import ComplexGeometry.Surface.Intersection.Curvature.PositiveLifts
public import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology

/-!
# Obtaining a positive representative from a Chern class
-/

@[expose] public noncomputable section

open TopologicalSpace ComplexGeometry Complex Filter Function Set TauCeti ContinuousAlternatingMap
open scoped Topology ContDiff Manifold TauCeti.ComplexManifold
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry.SurfaceAnalysis.Potentials
namespace ComplexGeometry.SurfaceAnalysis.Curvature
set_option maxHeartbeats 2250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "R" => 𝓘(ℝ,E)
local notation "C" => 𝓘(ℂ,E)
local notation "D" => 𝓘(ℝ,ℂ)
local notation "J" => 𝓘(ℂ)

open RiemannSphere PointBlowup LineCocycle
open scoped RiemannSphere

variable [T2Space M] (e : E ≃L[ℂ] ℂ × ℂ) (p : M)
  (q : PointBlowup e p)

open Module

variable [CompactSpace M] [ConnectedSpace M]

variable [Subsingleton (holomorphicCohomology E M 1)]

theorem positive_from_chern (e : E ≃L[ℂ] ℂ × ℂ)
    (hl : ∀ z, ∃ L : LineCocycle E M M, surfaceIntegralDuality M
      (finrank_eq_two e) L.firstChern = z) :
    ∃ L : LineCocycle E M M, 0 < L.intersectionNumber (finrank_eq_two e) L := by
  let p : M := Classical.arbitrary _
  let φ := chartAt E p
  have ha : p ∈ φ.source := mem_chart_source _ _
  have : Nontrivial E := e.toEquiv.nontrivial
  have ht : ∀ᶠ z in 𝓝[≠] (φ p), z ∈ φ.target :=
    (φ.open_target.eventually_mem (φ.map_source ha)).filter_mono nhdsWithin_le_nhds
  obtain ⟨y,hy,hy'⟩ := (ht.and (eventually_mem_nhdsWithin)).exists
  have hn : φ.symm y ≠ p := fun h ↦ hy' (show y = φ p by rw [← h,φ.right_inv hy])
  obtain ⟨q,hq⟩ := surjective_blowdown e p (φ.symm y)
  apply positive_of_lifts e p q _ hl
  intro z hz
  apply hn
  rw [← hq]
  exact show q ∈ blowdown e p ⁻¹' {p} from (range_exceptional e p) ▸
    (show q ∈ range (exceptional e p) from ⟨z,hz⟩)

end ComplexGeometry.SurfaceAnalysis.Curvature
