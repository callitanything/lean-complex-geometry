module

public import ComplexGeometry.Surface.Exceptional.Coordinates.NormalCoordinates
public import ComplexGeometry.Surface.Exceptional.Normal.AffineNormalFrame
import ComplexGeometry.Manifold.Germ.AnalyticChart
import ComplexGeometry.Surface.Exceptional.Normal.NormalFrameAnalytic

/-!
# Linearizations and analytic changes on overlaps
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

theorem analytic_transition (hp : x ∈ closure (T.patch p)) (hq : x ∈ closure (T.patch q)) :
    AnalyticAt ℂ (T.transition p q) (T.center q x) :=
  analyticAt_change_chart (T.regular q x hq).ambient (T.regular p x hp).ambient

theorem analytic_change (C : IsEmbeddedRationalCurve E i) (hp : z ∈ T.affineCover.U p)
    (hq : z ∈ T.affineCover.U q) :
    AnalyticAt ℂ (uncurry (T.change p q)) (z,0) := by
  have hf : AnalyticAt ℂ Prod.fst ((z,(0 : E)) : ℂ × E) := analyticAt_fst
  have hj := (T.analytic_node C hq).comp_of_eq hf rfl
  have hi := (T.analytic_node C hp).comp_of_eq hf rfl
  have hs : AnalyticAt ℂ (fun u : ℂ × E ↦ u.2 + T.node q u.1) (z,0) :=
    analyticAt_snd.add hj
  have ht : AnalyticAt ℂ (T.transition p q) (T.node q z) :=
    T.analytic_transition (subset_closure hp) (subset_closure hq)
  exact (ht.comp_of_eq hs (zero_add _)).sub hi

theorem analytic_move (C : IsEmbeddedRationalCurve E i) (hp : z ∈ T.affineCover.U p)
    (hq : z ∈ T.affineCover.U q) {f : ℂ → E} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w ↦ T.move p q w (f w)) z := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have ht : AnalyticAt ℂ (T.transition p q) (T.node q z) :=
    T.analytic_transition (subset_closure hp) (subset_closure hq)
  apply (analytic_apply (ht.fderiv.comp (T.analytic_node C hq)) hf).congr
  filter_upwards with w
  simp only [move,tangentCoordChange_def,modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  rfl

theorem move_comp (hp : z ∈ T.affineCover.U p) (hq : z ∈ T.affineCover.U q)
    (hr : z ∈ T.affineCover.U r) (v : E) :
    T.move p q z (T.move q r z v) = T.move p r z v :=
  tangentCoordChange_comp (I := 𝓘(ℂ,E))
    (w := i r.val) (x := i q.val) (y := i p.val) (z := i ↑z) (v := v) (by
      simp only [extChartAt_source]
      exact ⟨⟨(T.good (x := ↑z) (a := r) hr).ambient,
        (T.good (x := ↑z) (a := q) hq).ambient⟩,(T.good (x := ↑z) (a := p) hp).ambient⟩)

theorem good_affine (hp : z ∈ T.affineCover.U p) : (T.frame p).Good ↑z := T.good hp

theorem move_tangent (hp : z ∈ T.affineCover.U p) (hq : z ∈ T.affineCover.U q) :
    T.move p q z (affineTangent E i q.val z) = affineTangent E i p.val z := by
  rw [(T.good_affine hq).affineTangent_eq,(T.good_affine hp).affineTangent_eq]
  exact tangentCoordChange_comp (I := 𝓘(ℂ,E))
    (w := i ↑z) (x := i q.val) (y := i p.val) (z := i ↑z) (by
      simp only [extChartAt_source]
      exact ⟨⟨mem_chart_source E _,(T.good_affine hq).ambient⟩,(T.good_affine hp).ambient⟩)

theorem project_move (hp : z ∈ T.affineCover.U p) (hq : z ∈ T.affineCover.U q) (v : E) :
    affineProject P p.val z (T.move p q z v) = affineProject P q.val z v := by
  rw [(T.good_affine hp).affineProject_eq,(T.good_affine hq).affineProject_eq]
  exact congrArg (P.project ↑z) (tangentCoordChange_comp (I := 𝓘(ℂ,E))
    (w := i q.val) (x := i p.val) (y := i ↑z) (z := i ↑z) (v := v) (by
      simp only [extChartAt_source]
      exact ⟨⟨(T.good_affine hq).ambient,(T.good_affine hp).ambient⟩,mem_chart_source E _⟩))

end Atlas

end ExceptionalNeighborhood

end ComplexGeometry
