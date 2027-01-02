module

public import ComplexGeometry.LineBundle.Section.Restriction
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import ComplexGeometry.Fibration.Section.Chart.FiberTransitions
public import ComplexGeometry.Fibration.Section.Chart.FiniteFiberCover
import ComplexGeometry.Fibration.Section.Chart.PatchSection

/-!
# Building a section on the inverse image of an open set

Joint analyticity in the ambient coordinates makes the coefficients
holomorphic on the tube. The point of normalization gives a nonzero
value on every fiber of this tube.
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

/-- Work in the parameter chart centered at b. -/
theorem exists_tube_section_of_family (hp : Continuous p)
    {i : ι} {w : F} (hw : w ∈ interior (Q i).K) (u : ℂ → ι → F → ℂ)
    (hu : ∀ᶠ s in 𝓝 (chartAt ℂ b b), CoversAt Q s ∧
      (equations Q).SectionAt s (u s) ∧ u s i w = 1 ∧
      ∀ j, ∀ y ∈ interior (Q j).K, AnalyticAt ℂ (fun z : F × ℂ ↦ u z.2 j z.1) (y, s)) :
    ∃ U : Opens B, b ∈ U ∧ ∃ v : L.sectionsOn (fiberTube hp U),
      ∀ c : U, ∃ x, tubeProjection hp U x = c ∧ v.val x ≠ 0 := by
  let ψ := chartAt ℂ b
  have hb := mem_chart_source ℂ b
  obtain ⟨W, hW, hWo, hbW⟩ := mem_nhds_iff.mp
    (inter_mem (ψ.open_source.mem_nhds hb) ((ψ.continuousAt hb).eventually hu))
  let U : Opens B := ⟨W, hWo⟩
  let T := fiberTube hp U
  let a : T → ℂ := fun x ↦ ψ (p x.val)
  have hr (x : T) : p x.val = ψ.symm (a x) := (ψ.left_inv (hW x.property).1).symm
  have hc (x : T) : CoversAt Q (a x) := (hW x.property).2.1
  have hsec (x : T) : (equations Q).Solves (a x) 0 (u (a x)) :=
    solves_of_sectionAt (hW x.property).2.2.1
  have hval (j : ι) (x : T) (hx : x.val ∈ (Q j).domain) :
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞
        (fun z : T ↦ u (a z) j ((Q j).chart.coord z.val).1) x := by
    have hg : AnalyticAt ℂ (fun z : F × ℂ ↦ u z.2 j z.1) ((Q j).chart.coord x.val) := by
      rw [(Q j).coord_eq hx.1 (rfl : p x.val = p x.val)]
      exact (hW x.property).2.2.2.2 j _ hx.2
    have hq := ((Q j).contMDiffAt_coord hx.1).comp x
      (contMDiff_subtypeVal (U := T)).contMDiffAt
    apply ((contMDiffAt_iff_contDiffAt.mpr hg.contDiffAt).comp x hq).congr_of_eventuallyEq
    filter_upwards [((Q j).open_domain.preimage continuous_subtypeVal).mem_nhds hx] with y hy
    change u (a y) j _ = u ((Q j).chart.coord y.val).2 j _
    rw [(Q j).chart.proj y.val hy.1.1]
    rfl
  obtain ⟨s, hs⟩ := exists_section_of_solutions (contMDiff_subtypeVal (U := T))
    (fun y ↦ u (a y)) a (fun y ↦ (hc y).1) hr
    (fun y ↦ (hc y).2.2 y.val (hr y)) hsec hval
  refine ⟨U, hbW, s, ?_⟩
  intro c
  have hz := (hW c.property).2.1.2.1 i w (interior_subset hw)
  have he : p ((Q i).chart.coord.invFun (w, ψ c.val)) = c.val :=
    ((Q i).proj_inv hz).trans (ψ.left_inv (hW c.property).1)
  let x : T := ⟨(Q i).chart.coord.invFun (w, ψ c.val), by
    change p _ ∈ U
    rw [he]
    exact c.property⟩
  have hx : x.val ∈ (Q i).domain := (Q i).inv_mem_domain hz hw
  refine ⟨x, Subtype.ext he, ?_⟩
  have hcoord : (Q i).chart.coord x.val = (w, ψ c.val) := (Q i).coord_inv hz
  have hax : a x = ψ c.val := congrArg ψ he
  have hcoef := hs i x hx
  rw [hcoord, hax] at hcoef
  have ho : (L.restrict T).coeff s.val (Q i).frame x = 1 :=
    hcoef.trans (hW c.property).2.2.2.1
  exact mt ((L.restrict T).coeff_eq_zero_iff s.val hx.1.2).mpr (ho.trans_ne one_ne_zero)

end ComplexGeometry.LineCocycle.FiberPatch
