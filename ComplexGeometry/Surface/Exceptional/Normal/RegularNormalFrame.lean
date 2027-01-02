module

public import ComplexGeometry.Surface.Exceptional.Normal.NormalFrame
public import ComplexGeometry.Analysis.Cousin.GrowthPartition
import ComplexGeometry.Divisor.NormalBundle.NormalChart
import ComplexGeometry.Surface.Exceptional.Coordinates.SphereCovectors

/-!
# Neighborhoods of regular tangent and normal frames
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

namespace Frame

variable (F : Frame P a)

structure Good (x : RiemannSphere) : Prop where
  sphere : x ∈ (chartAt ℂ a).source
  ambient : i x ∈ (chartAt E (i a)).source
  line : x ∈ hyperplane.domain a
  reg_tangent : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ (tangent E i a) x
  reg_normal : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E →L[ℂ] ℂ) ∞ (normal P a) x
  reg_lift : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ F.lift x
  reg_along : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E →L[ℂ] ℂ) ∞ F.along x
  along_tangent : F.along x (tangent E i a x) = 1
  normal_lift : normal P a x (F.lift x) = 1

theorem eventually_good (e : E ≃L[ℂ] ℂ × ℂ) (C : IsEmbeddedRationalCurve E i) :
    ∀ᶠ x in 𝓝 a, F.Good x := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have ht : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ (tangent E i a) a :=
    contMDiffAt_chartDifferential (C.holomorphic a) 1
  have hu := F.read.continuous.continuousAt.comp ht.continuousAt
  have hv := (P.regular a F.vector).continuousAt
  filter_upwards [NormalProjection.eventually_chart (L := hyperplane) C.holomorphic a,
    regular_near ht,regular_near (regular_normal P e a),regular_near F.regular_lift,
    regular_near (F.regular_along C),hu.eventually_ne F.tangent_ne,
    hv.eventually_ne F.normal_ne] with x hx ht hn hl ha hu hv
  exact ⟨hx.1,hx.2.1,hx.2.2,ht,hn,hl,ha,F.along_tangent hu,F.normal_lift hv⟩

/-- All five quantities are measured in fixed coordinates. -/
def size (x : RiemannSphere) : ℝ :=
  max (ProjectiveGrowth.weight (chartAt ℂ a x)) <|
    max ‖tangent E i a x‖ <| max ‖normal P a x‖ <| max ‖F.lift x‖ ‖F.along x‖

variable {F}

theorem Good.continuous_size (h : F.Good x) : ContinuousAt F.size x :=
  (continuousAt_const.max ((chartAt ℂ a).continuousAt h.sphere).norm).max
    (h.reg_tangent.continuousAt.norm.max
      (h.reg_normal.continuousAt.norm.max
        (h.reg_lift.continuousAt.norm.max h.reg_along.continuousAt.norm)))

theorem one_le_size (F : Frame P a) (x : RiemannSphere) : 1 ≤ F.size x :=
  (ProjectiveGrowth.one_le_weight _).trans (le_max_left _ _)

theorem exists_patch (F : Frame P a) (e : E ≃L[ℂ] ℂ × ℂ) (C : IsEmbeddedRationalCurve E i) :
    ∃ U : Set RiemannSphere, IsOpen U ∧ a ∈ U ∧ ∀ x ∈ closure U,
      F.Good x ∧ F.size x ≤ F.size a + 1 := by
  have hg := F.eventually_good e C
  have hc := hg.self_of_nhds.continuous_size
  have hh := hc.eventually (gt_mem_nhds (lt_add_of_pos_right (F.size a) one_pos))
  obtain ⟨V,hV,hc',hs⟩ := exists_mem_nhds_isClosed_subset (hg.and hh)
  refine ⟨interior V,isOpen_interior,mem_interior_iff_mem_nhds.mpr hV,fun x hx ↦ ?_⟩
  have hu := hs (closure_minimal interior_subset hc' hx)
  exact ⟨hu.1,le_of_lt hu.2⟩

end Frame

end ExceptionalNeighborhood

end ComplexGeometry
