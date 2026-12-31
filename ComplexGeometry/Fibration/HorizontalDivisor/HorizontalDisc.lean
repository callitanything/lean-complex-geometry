module

public import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalBox

/-!
# Centers and separation of parallel transverse discs
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Metric Manifold

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

namespace HorizontalBox

variable (H : HorizontalBox E p b x)
  {w v : ℂ}

def point (w : ℂ) : X := H.chart.symm (w,0)

theorem point_mem_disc (w : ℂ) : H.point w ∈ H.disc w :=
  ⟨0, mem_closedBall_self H.pos.le, rfl⟩

theorem point_center : H.point (H.chart x).1 = x := by
  rw [point, ← H.center, Prod.mk.eta]
  exact H.chart.left_inv H.source

theorem point_fiber (hw : w ∈ H.parameters) : p (H.point w) = b :=
  (H.fiber (w,0) (H.mem_box hw (mem_closedBall_self H.pos.le))).mpr rfl

theorem disc_chart (hw : w ∈ H.parameters) {z : ℂ} (hz : z ∈ closedBall 0 H.radius) :
    H.chart (H.chart.symm (w,z)) = (w,z) :=
  H.chart.right_inv (H.inside (H.mem_box hw hz))

theorem fst_eq_of_mem_disc (hw : w ∈ H.parameters) {y : X} (hy : y ∈ H.disc w) :
    (H.chart y).1 = w := by
  obtain ⟨z,hz,rfl⟩ := hy
  exact congrArg Prod.fst (H.disc_chart hw hz)

theorem disjoint_disc (hw : w ∈ H.parameters) (hv : v ∈ H.parameters) (hne : w ≠ v) :
    Disjoint (H.disc w) (H.disc v) := by
  exact disjoint_left.mpr fun _ ha hb ↦ hne
    ((H.fst_eq_of_mem_disc hw ha).symm.trans (H.fst_eq_of_mem_disc hv hb))

theorem injOn_point : InjOn H.point H.parameters := by
  intro w hw v hv he
  exact by_contra fun hn ↦ disjoint_left.mp (H.disjoint_disc hw hv hn)
    (H.point_mem_disc w) (he.symm ▸ H.point_mem_disc v)

theorem inter_fiber_disc (hw : w ∈ H.parameters) :
    H.disc w ∩ p ⁻¹' {b} = {H.point w} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨⟨H.point_mem_disc w,H.point_fiber hw⟩,?_⟩
  rintro y ⟨⟨z,hz,rfl⟩,hy⟩
  have he : z = 0 := (H.fiber _ (H.mem_box hw hz)).mp hy
  exact he ▸ rfl

theorem compact_disc (hw : w ∈ H.parameters) : IsCompact (H.disc w) := by
  apply (isCompact_closedBall _ _).image_of_continuousOn
  intro z hz
  have h := (H.chart.symm.isLocalDiffeomorphAt _ _ _ (H.inside (H.mem_box hw hz))).contMDiffAt.continuousAt
  exact (h.comp (f := fun t : ℂ ↦ (w,t)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

end HorizontalBox

end ComplexGeometry
