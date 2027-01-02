module

public import ComplexGeometry.Surface.Exceptional.Normal.FiniteNormalCover
import ComplexGeometry.Surface.Exceptional.Coordinates.SphereCovectors

/-!
# Translation of the surface charts along the curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

namespace ExceptionalNeighborhood

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {i : RiemannSphere → X} {a x : RiemannSphere} {z : ℂ}
variable [FiniteDimensional ℂ E] {P : NormalProjection E i (hyperplane.power (-1))}

open ProjectiveGrowth

namespace Atlas

variable (T : Atlas P) {p q r : ↥T.centers}

def chart (p : ↥T.centers) := chartAt E (i p.val)

def center (p : ↥T.centers) (x : RiemannSphere) : E := T.chart p (i x)

def node (p : ↥T.centers) (z : ℂ) : E := T.center p ↑z

def transition (p q : ↥T.centers) : E → E := T.chart p ∘ (T.chart q).symm

def change (p q : ↥T.centers) (z : ℂ) (v : E) : E :=
  T.transition p q (v + T.node q z) - T.node p z

def move (p q : ↥T.centers) (z : ℂ) : E →ₗ[ℂ] E :=
  (tangentCoordChange 𝓘(ℂ,E) (i q.val) (i p.val) (i ↑z)).toLinearMap

theorem regular_center (C : IsEmbeddedRationalCurve E i) (hp : x ∈ closure (T.patch p)) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ (T.center p) x :=
  (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas _) (T.regular p x hp).ambient).comp x
    (C.holomorphic x)

theorem analytic_node (C : IsEmbeddedRationalCurve E i) (hp : z ∈ T.affineCover.U p) :
    AnalyticAt ℂ (T.node p) z := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  exact affine_analytic (T.regular_center C (subset_closure hp))

theorem node_mem (hp : z ∈ T.affineCover.U p) : T.node p z ∈ (T.chart p).target :=
  (T.chart p).map_source (T.good (x := ↑z) (a := p) hp).ambient

theorem transition_node (p : ↥T.centers) (hq : z ∈ T.affineCover.U q) :
    T.transition p q (T.node q z) = T.node p z :=
  congrArg (T.chart p) ((T.chart q).left_inv (T.good (x := ↑z) (a := q) hq).ambient)

theorem change_zero (p : ↥T.centers) (hq : z ∈ T.affineCover.U q) :
    T.change p q z 0 = 0 := by
  rw [change,zero_add,T.transition_node p hq,sub_self]

theorem change_compose (p : ↥T.centers) (hq : z ∈ T.affineCover.U q)
    (hr : z ∈ T.affineCover.U r) :
    T.change p q z ∘ T.change q r z =ᶠ[𝓝 0] T.change p r z := by
  have hc : ContinuousAt (fun v ↦ (T.chart r).symm (v + T.node r z)) 0 :=
    ((T.chart r).symm.continuousAt (by rw [zero_add]; exact T.node_mem hr)).comp
      (continuousAt_id.add continuousAt_const)
  have he : (T.chart r).symm ((0 : E) + T.node r z) ∈ (T.chart q).source := by
    rw [zero_add, node,center,(T.chart r).left_inv (T.good (x := ↑z) (a := r) hr).ambient]
    exact (T.good (x := ↑z) (a := q) hq).ambient
  filter_upwards [hc.preimage_mem_nhds ((T.chart q).open_source.mem_nhds he)] with v hv
  simp only [comp_apply,change,sub_add_cancel,transition]
  rw [(T.chart q).left_inv hv]

theorem derivative_change (p q : ↥T.centers) (z : ℂ) (v : E) :
    fderiv ℂ (T.change p q z) 0 v = T.move p q z v := by
  unfold change move
  rw [fderiv_sub_const,fderiv_comp_add_right,zero_add,
    tangentCoordChange_def,modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  rfl

end Atlas

end ExceptionalNeighborhood

end ComplexGeometry
