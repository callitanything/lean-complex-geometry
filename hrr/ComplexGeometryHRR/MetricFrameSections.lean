module

public import ComplexGeometryHRR.MetricConjugateFiber
public import ANNS.ChapterIII.BundlePresentation
public import AtiyahSinger.Topology.ModelBundleTopology

@[expose] public section

/-! Constant vectors in an actual holomorphic frame vary continuously
on that frame's base. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open scoped Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (TotalSpace (H r) V)] (P : HolBundle.Presentation A V r)

/-- The original frame write map, evaluated on a fixed vector, is continuous. -/
theorem continuous_frame_vector (i : P.I) (v : H r) :
    letI := modelTopology (H r) V
    Continuous (fun x : P.U i ↦ (⟨x.val, P.write i x.val v⟩ : TotalSpace Unit V)) := by
  let := modelTopology (H r) V
  apply continuous_induced_rng.mpr
  have hp : Continuous (fun x : P.U i ↦ (x.val, v)) := continuous_subtypeVal.prodMk continuous_const
  have ht : ∀ x : P.U i, (x.val, v) ∈ (P.e i).baseSet ×ˢ Set.univ :=
    fun x ↦ ⟨x.property, Set.mem_univ _⟩
  have hc := (P.e i).continuousOn_symm.comp_continuous hp ht
  apply hc.congr
  intro x
  change (⟨x.val, (P.e i).symm x.val v⟩ : TotalSpace (H r) V) = ⟨x.val, P.write i x.val v⟩
  let := P.linear i
  congr 1
  exact ((P.e i).symmₗ_apply (R := ℂ) x.property v).symm

end IndexInterop
