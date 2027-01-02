module

public import ComplexGeometry.Fibration.Section.Chart.FiniteFiberCover
import ComplexGeometry.Fibration.Section.Chart.PatchSection
public import ComplexGeometry.Fibration.Section.Chart.FiberReading

/-!
# Fiber sections and solutions of the chart equations

A section gives coefficients on the compact patches. A solution
on their interiors glues to a global section of the same fiber.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.FiberPatch

variable {E F M B κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : M → B} {b c : B} {L : LineCocycle E M κ}

variable {ι : Type*} {Q : ι → FiberPatch F p b L}
  [FiniteDimensional ℂ F] {t : ℂ}

theorem CoversAt.covers (h : CoversAt Q t) : (equations Q).Covers t := by
  intro i w hw
  have hz := h.2.1 i w hw
  obtain ⟨j, hj⟩ := h.2.2 _ ((Q i).proj_inv hz)
  exact ⟨j, hz, hj⟩

variable (h : CoversAt Q t) (A : EmbeddedAtlas F E (p ⁻¹' {(chartAt ℂ b).symm t}))

include h

theorem CoversAt.exists_section_of_solves {g : ι → F → ℂ} (hg : (equations Q).Solves t 0 g) :
    letI := A.chartedSpace
    ∃ s : (L.pullback A.contMDiff_val).sections,
      ∀ i, ∀ w ∈ interior (Q i).K, (Q i).read t s.val w = g i w := by
  let := A.chartedSpace
  have hv (i : ι) (x : ↥(p ⁻¹' {(chartAt ℂ b).symm t})) (hx : x.val ∈ (Q i).domain) :
      ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞
        (fun y : ↥(p ⁻¹' {(chartAt ℂ b).symm t}) ↦ g i ((Q i).chart.coord y.val).1) x := by
    have hd := ((Q i).contMDiffAt_vertical hx.1).comp x A.contMDiff_val.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mpr (hg.1 i _ hx.2).contDiffAt).comp x hd
  obtain ⟨s, hs⟩ := exists_section_of_solutions A.contMDiff_val (fun _ ↦ g) (fun _ ↦ t)
    (fun _ ↦ h.1) (fun x ↦ x.property) (fun x ↦ h.2.2 _ x.property) (fun _ ↦ hg) hv
  refine ⟨s, ?_⟩
  intro i w hw
  have hz := h.2.1 i w (interior_subset hw)
  let x : ↥(p ⁻¹' {(chartAt ℂ b).symm t}) :=
    ⟨(Q i).chart.coord.invFun (w, t), (Q i).proj_inv hz⟩
  have hx : x.val ∈ (Q i).domain := (Q i).inv_mem_domain hz hw
  rw [(Q i).read_eq A.contMDiff_val s.val (x := x) rfl, hs i x hx]
  exact congrArg (fun z : F × ℂ ↦ g i z.1) ((Q i).coord_inv hz)

variable (hr : letI := A.chartedSpace
               Module.finrank ℂ (L.pullback A.contMDiff_val).sections = 1)

include hr

/-- A nonzero fiber section has a nonzero value in an interior
of the chosen cover. The resulting coefficients extend across the
boundaries of all the compact patches. -/
theorem CoversAt.exists_sectionAt :
    ∃ f, (equations Q).SectionAt t f ∧ ∃ i, ∃ w ∈ interior (Q i).K, f i w ≠ 0 := by
  let := A.chartedSpace
  let := Module.nontrivial_of_finrank_eq_succ hr
  obtain ⟨s, hs⟩ := exists_ne (0 : (L.pullback A.contMDiff_val).sections)
  have hex : ∃ x, s.val x ≠ 0 := by
    by_contra! hz
    exact hs (Subtype.ext (funext hz))
  obtain ⟨x, hx⟩ := hex
  obtain ⟨i, hi⟩ := h.2.2 x.val x.property
  refine ⟨_, sectionAt_read h.1 h.2.1 A s, i, ((Q i).chart.coord x.val).1, hi.2, ?_⟩
  rw [(Q i).read_coord A.contMDiff_val s.val hi.1 h.1 x.property]
  exact mt ((L.pullback A.contMDiff_val).coeff_eq_zero_iff s.val hi.1.2).mp hx

/-- Once a solution is nonzero at one point, the rank hypothesis
makes evaluation there injective on the solutions on the interiors. -/
theorem CoversAt.separates {f : ι → F → ℂ} (hf : (equations Q).Solves t 0 f)
    {i : ι} {w : F} (hw : w ∈ interior (Q i).K) (hn : f i w ≠ 0) :
    (equations Q).Separates t i w := by
  let := A.chartedSpace
  obtain ⟨s, hs⟩ := h.exists_section_of_solves A hf
  have hnon : s ≠ 0 := by
    intro hz
    apply hn
    rw [← hs i w hw, hz]
    exact (Q i).read_zero
  intro g hg hz
  obtain ⟨v, hv⟩ := h.exists_section_of_solves A hg
  obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' _ hnon).mp hr v
  have hv' (j) (x) (hx : x ∈ interior (Q j).K) : a * f j x = g j x := by
    rw [← hv j x hx, ← hs j x hx]
    exact ((Q j).read_smul s.val a).symm
  have ha := (mul_eq_zero.mp ((hv' i w hw).trans hz)).resolve_right hn
  intro j x hx
  rw [← hv' j x hx, ha, zero_mul]

end ComplexGeometry.LineCocycle.FiberPatch
