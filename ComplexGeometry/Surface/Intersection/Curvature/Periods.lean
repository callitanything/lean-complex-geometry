module

import ComplexGeometry.Surface.Period.Pointwise.RealPeriods
import ComplexGeometry.Surface.Intersection.Curvature.PositiveIntegral
import ComplexGeometry.Surface.MinimalModel.Sequence.PointBlowdownBetti
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Blowup.PointBlowupAtlas
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
import ComplexGeometry.Surface.Blowup.DirectImage.Cohomology
import ComplexGeometry.Surface.Intersection.Curvature.Pairing
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Full real periods from a line bundle of positive square
-/

@[expose] public noncomputable section

open TopologicalSpace ComplexGeometry Complex Filter Function Set TauCeti ContinuousAlternatingMap
open scoped Topology ContDiff Manifold TauCeti.ComplexManifold
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry.SurfaceAnalysis.Potentials
namespace ComplexGeometry.SurfaceAnalysis.Curvature
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]

open RiemannSphere PointBlowup LineCocycle Module
variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

omit [FiniteDimensional ℂ E] [CompactSpace M] [ConnectedSpace M] in
theorem first_dimension_blowup (e : E ≃L[ℂ] ℂ × ℂ) (p : M) :
    finrank ℂ (holomorphicCohomology E (PointBlowup e p) 1) =
      finrank ℂ (holomorphicCohomology E M 1) := by
  let l := moduleCohomologyEquiv 1 (trivialModuleIso E M)
  let l' := moduleCohomologyEquiv 1 (trivialModuleIso E (PointBlowup e p))
  let g : holomorphicCohomology E M 1 ≃ₗ[ℂ] holomorphicCohomology E (PointBlowup e p) 1 :=
    (l.symm.trans (PointBlowup.cohomologyEquiv e p (trivial E M) 1)).trans l'
  exact g.finrank_eq.symm

theorem full_periods_of_positive_square {d : finrank ℂ E = 2}
    {ι : Type} (L : LineCocycle E M ι) (hL : 0 < L.intersectionNumber d L) :
    ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ≤ firstBettiNumber M := by
  let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [d,finrank_prod])
  let p : M := Classical.arbitrary _
  let φ := chartAt E p
  have ha : p ∈ φ.source := mem_chart_source _ _
  have : Nontrivial E := e.toEquiv.nontrivial
  have ht : ∀ᶠ z in 𝓝[≠] (φ p), z ∈ φ.target :=
    (φ.open_target.eventually_mem (φ.map_source ha)).filter_mono nhdsWithin_le_nhds
  obtain ⟨y,hy,hy'⟩ := (ht.and (eventually_mem_nhdsWithin)).exists
  have hn : φ.symm y ≠ p := fun h ↦ hy' (show y = φ p by rw [← h,φ.right_inv hy])
  obtain ⟨q,hq⟩ := surjective_blowdown e p (φ.symm y)
  have hq' : ∀ z, exceptional e p z ≠ q := by
    intro z hz
    apply hn
    rw [← hq]
    exact show q ∈ blowdown e p ⁻¹' {p} from (range_exceptional e p) ▸
      (show q ∈ range (exceptional e p) from ⟨z,hz⟩)
  let u : Weight (up e p q L) := (weight_exists _).some
  have hh := integrated_lift_positive e p q hq' L hL u
  let r := forms (M:=PointBlowup e q) d
  have hu : r.holds (up e p q L).eulerClass u.form := ⟨_,_,u,rfl,rfl⟩
  have hc := full_periods_of_positive d (r.closed hu) u.invariant hh
  rwa [first_dimension_blowup e q,first_dimension_blowup e p,
    (PointBlowup.bettiNumbers e q).1,(PointBlowup.bettiNumbers e p).1] at hc

end ComplexGeometry.SurfaceAnalysis.Curvature
