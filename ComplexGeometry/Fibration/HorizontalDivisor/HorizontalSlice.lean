module

public import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalBoundary
public import ComplexGeometry.AnalyticSet.Equation.RegularEquation
public import ComplexGeometry.Manifold.Immersion.ImmersionSlice
import ComplexGeometry.AnalyticSet.Hypersurface.HypersurfaceEquation
import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalDisc
import ComplexGeometry.Manifold.Embedding.SliceCoordinates

/-!
# Regular local equations of the horizontal discs in the tube
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Metric Manifold

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

theorem isRegularEquationAt_fst_sub (w : ℂ) (a : ℂ × ℂ) :
    IsRegularEquationAt (ℂ × ℂ) {z : ℂ × ℂ | z.1 = w} (fun z ↦ z.1 - w) a := by
  let L := ContinuousLinearMap.fst ℂ ℂ ℂ
  refine ⟨contMDiffAt_iff_contDiffAt.mpr (contDiffAt_fst.sub contDiffAt_const),
    Eventually.of_forall fun _ ↦ sub_eq_zero,?_⟩
  intro _
  have hd : HasFDerivAt (fun z : ℂ × ℂ ↦ z.1 - w) L a := L.hasFDerivAt.sub_const w
  rw [mfderiv_eq_fderiv, hd.fderiv]
  exact fun z ↦ ⟨(z,0),rfl⟩

namespace HorizontalBox

variable (H : HorizontalBox E p b x) {w : ℂ} [T2Space B] (hp : Continuous p)
  {y : X} (hw : w ∈ H.parameters) (hy : y ∈ H.disc w) (hu : p y ∈ H.baseOpen hp)

omit [T2Space B] in
include hw hy in
theorem mem_source_of_disc : y ∈ H.chart.source := by
  obtain ⟨z,hz,rfl⟩ := hy
  exact H.chart.map_target (H.inside (H.mem_box hw hz))

include hw hy hu

theorem eventually_disc_iff :
    ∀ᶠ u in 𝓝 y, u ∈ H.disc w ↔ (H.chart u).1 = w := by
  have hs := H.mem_source_of_disc hw hy
  have hz : (H.chart y).2 ∈ ball (0 : ℂ) H.radius := by
    obtain ⟨z,hz,rfl⟩ := hy
    change (H.chart (H.chart.symm (w,z))).2 ∈ _
    rw [H.disc_chart hw hz]
    exact H.interior_of_mem_baseOpen hp hw hz hu
  have hc := (H.chart.isLocalDiffeomorphAt _ _ _ hs).contMDiffAt.continuousAt
  filter_upwards [H.chart.open_source.mem_nhds hs, hc.snd.eventually
    (isOpen_ball.eventually_mem hz)] with u h h'
  refine ⟨H.fst_eq_of_mem_disc hw,fun he ↦ ⟨(H.chart u).2,ball_subset_closedBall h',?_⟩⟩
  change H.chart.symm (w,(H.chart u).2) = u
  rw [← he,Prod.mk.eta]
  exact H.chart.left_inv h

variable [IsManifold 𝓘(ℂ,E) ∞ X]

theorem regular_disc : IsRegularEquationAt E (H.disc w) (fun u ↦ (H.chart u).1 - w) y :=
  (isRegularEquationAt_fst_sub w (H.chart y)).comap
    (H.chart.isLocalDiffeomorphAt _ _ _ (H.mem_source_of_disc hw hy))
    (H.eventually_disc_iff hp hw hy hu)

theorem slice_disc [FiniteDimensional ℂ E] (e : E ≃ₗ[ℂ] ℂ × ℂ) :
    IsHolomorphicSliceAt ℂ ℂ E (H.disc w) y :=
  (H.regular_disc hp hw hy hu).slice e hy

end HorizontalBox

end ComplexGeometry
