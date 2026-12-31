module

public import ComplexGeometry.Fibration.Section.Chart.FiberPatch
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# A single finite cover for the fibers of a proper submersion

The compact sets in the vertical models remain valid near the center
of the base chart. Properness keeps the nearby fibers inside the
union of the same open patches of the total space.
-/

@[expose] public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.FiberPatch

variable {E F M B κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : M → B} {b c : B} {L : LineCocycle E M κ}
  {ι : Type*}

/-- Coverage and compact patch validity at a base coordinate. -/
def CoversAt (Q : ι → FiberPatch F p b L) (t : ℂ) : Prop :=
  t ∈ (chartAt ℂ b).target ∧ (∀ i, (Q i).Valid t) ∧
  ∀ x, p x = (chartAt ℂ b).symm t → ∃ i, x ∈ (Q i).domain

theorem CoversAt.eventually [Finite ι] {Q : ι → FiberPatch F p b L}
    {t : ℂ} (h : CoversAt Q t) (hcl : IsClosedMap p) :
    ∀ᶠ s in 𝓝 t, CoversAt Q s := by
  classical
  let G : Set M := ⋃ i, (Q i).domain
  have hG : IsOpen G := isOpen_iUnion fun i ↦ (Q i).open_domain
  have hclosed : IsClosed (p '' Gᶜ) := hcl _ hG.isClosed_compl
  have hnot : (chartAt ℂ b).symm t ∉ p '' Gᶜ := by
    rintro ⟨x, hx, hpx⟩
    obtain ⟨i, hi⟩ := h.2.2 x hpx
    exact hx (mem_iUnion.mpr ⟨i, hi⟩)
  have hbase := ((chartAt ℂ b).continuousAt_symm h.1).preimage_mem_nhds
    (hclosed.isOpen_compl.mem_nhds hnot)
  have hvalid : ∀ᶠ s in 𝓝 t, ∀ i, (Q i).Valid s := by
    exact Filter.eventually_all.mpr (fun i ↦ (Q i).eventually_valid (h.2.1 i))
  filter_upwards [(chartAt ℂ b).open_target.mem_nhds h.1, hvalid, hbase] with s hs hv hb
  refine ⟨hs, hv, ?_⟩
  intro x hx
  have hxG : x ∈ G := by
    by_contra hn
    exact hb ⟨x, hn, hx⟩
  exact mem_iUnion.mp hxG

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ) ∞ B]
  (e : E ≃ₗ[ℂ] F × ℂ) (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (L) (b)

include e hp

theorem exists_patch {x : M} (hx : p x = b)
    (hd : Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) :
    ∃ Q : FiberPatch F p b L, x ∈ Q.domain ∧ Q.Valid (chartAt ℂ b b) := by
  obtain ⟨C, hxC⟩ := exists_submersionChart e hp hd hx
  let Q₀ : FiberPatch F p b L := ⟨C, L.indexAt x, ∅, isCompact_empty⟩
  have hxR : x ∈ Q₀.region := ⟨hxC, L.mem_domain x⟩
  have hz := Q₀.mem_target hxR
  let a := (C.coord x).1
  let t := chartAt ℂ b b
  have hcoord : C.coord x = (a, t) := Q₀.coord_eq hxR hx
  have hat : (a, t) ∈ Q₀.target := hcoord ▸ hz
  have hcont : ContinuousAt (fun w : F ↦ (w, t)) a := continuousAt_id.prodMk continuousAt_const
  have hnear := hcont.preimage_mem_nhds (Q₀.open_target.mem_nhds hat)
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hnear
  let K := Metric.closedBall a (r / 2)
  let : ProperSpace F := FiniteDimensional.proper ℂ F
  have hK : IsCompact K := isCompact_closedBall _ _
  let Q : FiberPatch F p b L := ⟨C, L.indexAt x, K, hK⟩
  refine ⟨Q, ?_, ?_⟩
  · refine ⟨hxR, ?_⟩
    change a ∈ interior K
    exact mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds a (by positivity))
  · intro w hw
    have hw' : w ∈ Metric.ball a r := Metric.closedBall_subset_ball (by linarith) hw
    exact hrsub hw'

theorem exists_finite_cover (hpr : IsProperMap p)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) :
    ∃ (I : Finset ↥(p ⁻¹' {b})) (Q : ↥I → FiberPatch F p b L),
      CoversAt Q (chartAt ℂ b b) := by
  classical
  let T := p ⁻¹' {b}
  have hT : IsCompact T := hpr.isCompact_preimage isCompact_singleton
  have hpick (x : T) : ∃ Q : FiberPatch F p b L,
      x.val ∈ Q.domain ∧ Q.Valid (chartAt ℂ b b) :=
    exists_patch b L e hp x.property (hd x.val x.property)
  choose Q hmem hvalid using hpick
  have hcover : T ⊆ ⋃ x : T, (Q x).domain := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨I, hI⟩ := hT.elim_finite_subcover (fun x : T ↦ (Q x).domain)
    (fun x ↦ (Q x).open_domain) hcover
  refine ⟨I, fun i ↦ Q i.val, ?_⟩
  refine ⟨(chartAt ℂ b).map_source (mem_chart_source ℂ b), fun i ↦ hvalid i.val, ?_⟩
  intro x hx
  have hxb : p x = b := by
    simpa [(chartAt ℂ b).left_inv (mem_chart_source ℂ b)] using hx
  have hxi := hI hxb
  obtain ⟨z, hz⟩ := mem_iUnion.mp hxi
  obtain ⟨hzI, hzmem⟩ := mem_iUnion.mp hz
  exact ⟨⟨z, hzI⟩, hzmem⟩

end ComplexGeometry.LineCocycle.FiberPatch
