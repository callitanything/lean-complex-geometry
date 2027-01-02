module

public import ComplexGeometryHRR.MetricDualCoordinates
public import ANNS.ChapterIII.DualBundle

@[expose] public section

/-! The metric map into the actual dual bundle is continuous on each
original holomorphic frame. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open scoped Bundle InnerProductSpace Topology
attribute [local instance] sumTopology
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (TotalSpace (H r) V)] (P : HolBundle.Presentation A V r)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1000000 in
/-- Local continuity into the actual dual total-space topology. -/
theorem continuous_metric_dual_on_frame
    (h : letI := modelTopology (H r) V; ContinuousHermitianMetric V) (i : P.I) :
    letI := modelTopology (H r) V
    letI := h.isFiniteRank
    letI : ∀ x, NormedAddCommGroup (V x) := h.fiberNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℂ (V x) := h.fiberInnerProductSpace
    letI : ∀ x, FiniteDimensional ℂ (V x) := fun x ↦ finite_fiber (E := V) x
    letI := modelTopology (H r) (Dual.bundle P).V
    let W := {z : TotalSpace Unit V // z.proj ∈ P.U i}
    Continuous (fun z : W ↦ (⟨z.val.proj,
      conjugateMetricFiberEquiv (V z.val.proj) (Bar.conjugate (V z.val.proj) z.val.snd)⟩ :
        TotalSpace Unit (Dual.bundle P).V)) := by
  let := modelTopology (H r) V
  let := h.isFiniteRank
  let := h.fiberNormedAddCommGroup
  let := h.fiberInnerProductSpace
  let : ∀ x, FiniteDimensional ℂ (V x) := fun x ↦ finite_fiber (E := V) x
  let D := (Dual.bundle P).data
  let := modelTopology (H r) (Dual.bundle P).V
  let W := {z : TotalSpace Unit V // z.proj ∈ P.U i}
  let value (z : W) := conjugateMetricFiberEquiv (V z.val.proj) (Bar.conjugate (V z.val.proj) z.val.snd)
  let coord (z : W) := Dual.pack r (Dual.express P i z.val.proj (value z))
  have hc : Continuous coord := by
    apply continuous_pi
    intro j
    apply (continuous_frame_pairing P h i (Pi.single j 1)).congr
    intro z
    exact (metric_dual_coordinate P h i z.val.proj j z.val.snd).symm
  have hb : Continuous (fun z : W ↦ z.val.proj) :=
    (continuous_proj (E := V)).comp continuous_subtypeVal
  have ht : ∀ z : W, (z.val.proj, coord z) ∈ (D.e i).baseSet ×ˢ Set.univ :=
    fun z ↦ ⟨z.property, Set.mem_univ _⟩
  have hs := (D.e i).continuousOn_symm.comp_continuous (hb.prodMk hc) ht
  apply continuous_induced_rng.mpr
  apply hs.congr
  intro z
  change (⟨z.val.proj, (D.e i).symm z.val.proj (coord z)⟩ : TotalSpace (H r) (Dual.bundle P).V) = _
  let := D.linear i
  have hr : D.read i z.val.proj (value z) = coord z :=
    (Dual.coordinates P).read_eq z.property _
  congr 1
  rw [← (D.e i).symmₗ_apply (R := ℂ) z.property, ← hr]
  exact D.write_read z.property (value z)

end IndexInterop
