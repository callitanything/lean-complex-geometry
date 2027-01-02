module

public import ComplexGeometryHRR.MetricDualLocal
public import ANNS.ChapterIII.DualBundle

@[expose] public section

/-! The positive Hermitian metric identifies the conjugate of the original
bundle with its actual holomorphic dual as topological complex bundles. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open scoped Bundle InnerProductSpace Topology
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (TotalSpace (H r) V)] (P : HolBundle.Presentation A V r)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1000000 in
/-- The Riesz map is continuous in the actual dual topology. -/
def conjugateMetricBundleHom
    (h : letI := modelTopology (H r) V; ContinuousHermitianMetric V) :
    letI := modelTopology (H r) V
    letI := modelTopology (H r) (Dual.bundle P).V
    Hom (fun x ↦ Bar (V x)) (Dual.bundle P).V := by
  let := modelTopology (H r) V
  let := h.isFiniteRank
  let := modelTopology (H r) (Dual.bundle P).V
  let := coefficient_finite (Dual.bundle P).data
  let := h.fiberNormedAddCommGroup
  let := h.fiberInnerProductSpace
  let : ∀ x, FiniteDimensional ℂ (V x) := fun x ↦ finite_fiber (E := V) x
  refine ⟨fun x ↦ (conjugateMetricFiberEquiv (V x)).toLinearMap, ?_⟩
  apply continuous_of_cover_nhds (s := fun i : P.I ↦ (π Unit V) ⁻¹' (P.U i : Set X))
  · intro z
    obtain ⟨i, hi⟩ := P.cover z.proj
    exact ⟨i, ((P.U i).isOpen.preimage (continuous_proj (E := V))).mem_nhds hi⟩
  · intro i
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_metric_dual_on_frame P h i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The Hermitian metric gives a continuous isomorphism of the conjugate
bundle with the actual holomorphic dual. -/
def conjugateMetricBundleIso
    (h : letI := modelTopology (H r) V; ContinuousHermitianMetric V) :
    letI := modelTopology (H r) V
    letI := modelTopology (H r) (Dual.bundle P).V
    Iso (fun x ↦ Bar (V x)) (Dual.bundle P).V := by
  let := modelTopology (H r) V
  let := h.isFiniteRank
  let := modelTopology (H r) (Dual.bundle P).V
  let := coefficient_finite (Dual.bundle P).data
  let := h.fiberNormedAddCommGroup
  let := h.fiberInnerProductSpace
  let : ∀ x, FiniteDimensional ℂ (V x) := fun x ↦ finite_fiber (E := V) x
  exact (conjugateMetricBundleHom P h).toIso (fun x ↦ (conjugateMetricFiberEquiv (V x)).bijective)

end IndexInterop
