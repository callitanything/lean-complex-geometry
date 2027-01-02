module

public import ComplexGeometry.Surface.Exceptional.Normal.UniformNormalTube
public import ComplexGeometry.Analysis.Gluing.Arc.NormalArc
import ComplexGeometry.Manifold.Germ.AnalyticChart

/-!
# An analytic disc of common weighted radius in every chart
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

namespace Atlas.Arcs

variable {T : Atlas P} {p q r : ↥T.centers} {S : T.Arcs} {ρ : ℝ} {t : ℂ}

def output (S : T.Arcs) (p : ↥T.centers) (z t : ℂ) := S.sol.value p z t + T.node p z

@[simp] theorem output_zero (S : T.Arcs) (p : ↥T.centers) (z : ℂ) :
    S.output p z 0 = T.node p z := by simp [output]

theorem compatible_output [CompleteSpace E] (S : T.Arcs) (hp : z ∈ T.affineCover.U p)
    (hq : z ∈ T.affineCover.U q) :
    S.output p z =ᶠ[𝓝 0] T.transition p q ∘ S.output q z := by
  have h : S.sol.value p z =ᶠ[𝓝 0] T.change p q z ∘ S.sol.value q z :=
    S.sol.compatible hp hq
  filter_upwards [h] with t ht
  rw [output,ht,comp_apply,change,sub_add_cancel,comp_apply,output]

namespace Radius

variable (h : S.Radius ρ)

theorem scaled (S : T.Arcs) (ht : ‖t‖ * weight z < ρ) :
    ‖t‖ * (S.sol.scale * weight z) < ρ * S.sol.scale := by
  rw [mul_comm S.sol.scale,← mul_assoc]
  exact mul_lt_mul_of_pos_right ht S.sol.scale_pos

include h

theorem converges (ht : ‖t‖ * weight z < ρ) : ‖t‖ * (S.sol.scale * weight z) < 1 :=
  (scaled S ht).trans_le (h.small.trans (by norm_num))

variable [CompleteSpace E]

theorem valid (hp : z ∈ T.affineCover.U p) (hq : z ∈ T.affineCover.U q)
    (ht : ‖t‖ * weight z < ρ) :
    T.Valid p q (S.sol.value q z t) ↑z :=
  h.overlap ((S.sol.norm_value hq ((scaled S ht).le.trans h.small)).trans_lt
    (mul_lt_mul_of_pos_left (scaled S ht) (by norm_num))) hp hq

theorem analytic_output (hp : z ∈ T.affineCover.U p) (ht : ‖t‖ * weight z < ρ) :
    AnalyticAt ℂ (S.output p z) t := by
  have ha : AnalyticAt ℂ (S.sol.value p z) t :=
    (S.sol.analytic_value hp (h.converges ht)).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  exact ha.add analyticAt_const

theorem analytic_transition_output (hp : z ∈ T.affineCover.U p) (hq : z ∈ T.affineCover.U q)
    (ht : ‖t‖ * weight z < ρ) : AnalyticAt ℂ (T.transition p q ∘ S.output q z) t := by
  have hv := h.valid hp hq ht
  let y := (T.chart q).symm (S.output q z t)
  have hq' : y ∈ (T.chart q).source := (T.chart q).map_target hv.1
  have hp' : y ∈ (T.chart p).source := hv.2
  have ha : AnalyticAt ℂ (T.transition p q) (T.chart q y) :=
    analyticAt_change_chart hq' hp'
  exact ha.comp_of_eq (h.analytic_output hq ht) ((T.chart q).right_inv hv.1).symm

theorem transition_output (hp : z ∈ T.affineCover.U p) (hq : z ∈ T.affineCover.U q)
    (ht : ‖t‖ * weight z < ρ) : S.output p z t = T.transition p q (S.output q z t) := by
  let D := Metric.ball (0 : ℂ) (ρ / weight z)
  have hD (u : ℂ) : u ∈ D ↔ ‖u‖ * weight z < ρ := by
    unfold D
    rw [Metric.mem_ball,dist_zero_right,lt_div_iff₀ (weight_pos _)]
  have hi : AnalyticOnNhd ℂ (S.output p z) D :=
    fun _ hu ↦ h.analytic_output hp ((hD _).mp hu)
  have hj : AnalyticOnNhd ℂ (T.transition p q ∘ S.output q z) D :=
    fun _ hu ↦ h.analytic_transition_output hp hq ((hD _).mp hu)
  have h0 : (0 : ℂ) ∈ D := Metric.mem_ball_self (div_pos h.pos (weight_pos z))
  exact hi.eqOn_of_preconnected_of_eventuallyEq hj (convex_ball _ _).isPreconnected h0
    (S.compatible_output hp hq) ((hD t).mpr ht)

theorem overlap_output (hp : z ∈ T.affineCover.U p) (hq : z ∈ T.affineCover.U q)
    (ht : ‖t‖ * weight z < ρ) :
    (T.chart p).symm (S.output p z t) = (T.chart q).symm (S.output q z t) := by
  rw [h.transition_output hp hq ht]
  exact (T.chart p).left_inv (h.valid hp hq ht).2

end Radius

end Atlas.Arcs

end ExceptionalNeighborhood

end ComplexGeometry
