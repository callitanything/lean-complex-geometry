module

import ComplexGeometry.Fibration.Section.Chart.FiberReading
import ComplexGeometry.LineBundle.Frame.GlueCoefficients
public import ComplexGeometry.Fibration.Section.Chart.FiberTransitions
public import ComplexGeometry.LineBundle.Pullback.Basic

/-!
# From solutions of the chart equations to a section

Use the same open patches for gluing on an embedded fiber and
on a neighborhood of that fiber.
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

theorem change_of_solves {g : ι → F → ℂ} (h : (equations Q).Solves t 0 g)
    (ht : t ∈ (chartAt ℂ b).target)
    {x : M} (he : p x = (chartAt ℂ b).symm t)
    {i j : ι} (hi : x ∈ (Q i).domain) (hj : x ∈ (Q j).domain) :
    g i ((Q i).chart.coord x).1 =
      L.factor (Q j).frame (Q i).frame x * g j ((Q j).chart.coord x).1 := by
  have hcoord := (Q i).coord_eq_of_proj hi.1 ht he
  have hmem : (((Q i).chart.coord x).1, t) ∈ (Q i).overlap (Q j) := by
    rw [← hcoord]
    exact (Q i).mem_overlap (Q j) hi.1 hj
  have hq := h.2 i j _ hi.2 hmem
  change g i ((Q i).chart.coord x).1 -
    L.factor (Q j).frame (Q i).frame ((Q i).chart.coord.invFun (((Q i).chart.coord x).1, t)) *
      g j ((Q j).chart.coord ((Q i).chart.coord.invFun (((Q i).chart.coord x).1, t))).1 = 0 at hq
  rwa [← hcoord, (Q i).inv_coord hi.1, sub_eq_zero] at hq

theorem solves_of_sectionAt {g : ι → F → ℂ} (h : (equations Q).SectionAt t g) :
    (equations Q).Solves t 0 g :=
  ⟨fun i x hx ↦ h.1 i x (interior_subset hx),
    fun i j x hx ht ↦ h.2 i j x (interior_subset hx) ht⟩

/-- Glue on either a fiber or a tube. The parameter function may
be constant, in which case only analytic dependence on the vertical
coordinate is needed for the last hypothesis. -/
theorem exists_section_of_solutions {G Y : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [TopologicalSpace Y] [ChartedSpace G Y] {m : Y → M}
    (hm : ContMDiff 𝓘(ℂ, G) 𝓘(ℂ, E) ∞ m)
    (v : Y → ι → F → ℂ) (a : Y → ℂ)
    (ht : ∀ y, a y ∈ (chartAt ℂ b).target)
    (he : ∀ y, p (m y) = (chartAt ℂ b).symm (a y))
    (hcover : ∀ y, ∃ i, m y ∈ (Q i).domain)
    (hs : ∀ y, (equations Q).Solves (a y) 0 (v y))
    (hv : ∀ i y, m y ∈ (Q i).domain → ContMDiffAt 𝓘(ℂ, G) 𝓘(ℂ) ∞
      (fun z ↦ v z i ((Q i).chart.coord (m z)).1) y) :
    ∃ s : (L.pullback hm).sections, ∀ i y, m y ∈ (Q i).domain →
      (L.pullback hm).coeff s.val (Q i).frame y = v y i ((Q i).chart.coord (m y)).1 :=
  ((L.pullback hm).existsUnique_section_of_coefficients
      (fun i ↦ m ⁻¹' (Q i).domain) (fun i ↦ (Q i).frame)
      (fun i z ↦ v z i ((Q i).chart.coord (m z)).1)
      (fun i ↦ (Q i).open_domain.preimage hm.continuous) hcover
      (fun _ _ h ↦ h.1.2) hv
      (fun _ _ y hi hj ↦ change_of_solves (hs y) (ht y) (he y) hi hj)).exists

end ComplexGeometry.LineCocycle.FiberPatch
