module

public import ComplexGeometry.Surface.Exceptional.Coordinates.SurfaceNormalArcs
import ComplexGeometry.Analysis.Gluing.Arc.NormalArc

/-!
# Common chart domains along the curve

Compactness here is only that of the parameter sphere.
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

def Valid (p q : ↥T.centers) (v : E) (x : RiemannSphere) : Prop :=
  v + T.center q x ∈ (T.chart q).target ∧
    (T.chart q).symm (v + T.center q x) ∈ (T.chart p).source

theorem valid_near (C : IsEmbeddedRationalCurve E i) (p q : ↥T.centers) :
    ∀ᶠ v in 𝓝 (0 : E), ∀ x ∈ closure (T.patch p) ∩ closure (T.patch q),
      T.Valid p q v x := by
  have hk : IsCompact (closure (T.patch p) ∩ closure (T.patch q)) :=
    (isClosed_closure.inter isClosed_closure).isCompact
  apply hk.eventually_forall_of_forall_eventually
  intro x hx
  have hq : i x ∈ (T.chart q).source := (T.regular q x hx.2).ambient
  have hp : i x ∈ (T.chart p).source := (T.regular p x hx.1).ambient
  have hv : (0 : E) + T.center q x ∈ (T.chart q).target := by
    rw [zero_add]
    exact (T.chart q).map_source hq
  have hu : ContinuousAt Prod.snd ((0 : E),x) := continuousAt_snd
  have hc := (T.regular_center C hx.2).continuousAt.comp hu
  have h : ContinuousAt (fun y : E × RiemannSphere ↦ y.1 + T.center q y.2) (0,x) :=
    continuousAt_fst.add hc
  have hs : (T.chart q).symm ((0 : E) + T.center q x) ∈ (T.chart p).source := by
    rw [zero_add,center,(T.chart q).left_inv hq]
    exact hp
  exact (h.tendsto.eventually ((T.chart q).open_target.eventually_mem hv)).and
    ((((T.chart q).symm.continuousAt hv).comp_of_eq h rfl).tendsto.eventually
      ((T.chart p).open_source.eventually_mem hs))

theorem uniform_overlap (C : IsEmbeddedRationalCurve E i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : E, ‖v‖ < δ → ∀ p q, ∀ x ∈ T.patch p,
      x ∈ T.patch q → T.Valid p q v x := by
  have h : ∀ᶠ v in 𝓝 (0 : E), ∀ p q, ∀ x ∈ closure (T.patch p) ∩ closure (T.patch q),
      T.Valid p q v x := eventually_all.mpr fun p ↦ eventually_all.mpr (T.valid_near C p)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ,hδ,fun v hv p q x hp hq ↦ ?_⟩
  exact hb (show v ∈ Metric.ball (0 : E) δ by simpa using hv)
    p q x ⟨subset_closure hp,subset_closure hq⟩

variable {T} (S : T.Arcs)

namespace Arcs

structure Radius (ρ : ℝ) : Prop where
  pos : 0 < ρ
  small : ρ * S.sol.scale ≤ 1/2
  overlap : ∀ {v : E}, ‖v‖ < 2 * (ρ * S.sol.scale) → ∀ {p q x},
    x ∈ T.patch p → x ∈ T.patch q → T.Valid p q v x

theorem exists_radius : ∃ ρ, S.Radius ρ := by
  obtain ⟨δ,hδ,hv⟩ := T.uniform_overlap S.embedded
  let ρ := min 1 δ / (2 * S.sol.scale)
  have hs := S.sol.scale_pos
  have he : ρ * S.sol.scale = min 1 δ / 2 := by unfold ρ; field_simp
  refine ⟨ρ,by unfold ρ; positivity,?_,?_⟩
  · rw [he]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  · intro v h p q x hp hq
    rw [he,mul_div_cancel₀ _ two_ne_zero] at h
    exact hv v (h.trans_le (min_le_right _ _)) p q x hp hq

end Arcs

end Atlas

end ExceptionalNeighborhood

end ComplexGeometry
