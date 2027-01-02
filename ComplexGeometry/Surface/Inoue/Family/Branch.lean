module

import ComplexGeometry.Surface.Inoue.TypeN.Parameters
public import ComplexGeometry.Surface.Inoue.Map.Equations
import ComplexGeometry.Analysis.Gluing.Charts.AffineChartDerivative
import ComplexGeometry.Fibration.Section.Chart.FiberSolutions

/-!
# Holomorphic dependence of the horizontal coordinate

On each finite patch the inhomogeneous system has zero kernel.
Transfer joint analyticity back from these patches to arbitrary
continuous local branches of the covering.
-/
@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.CoverBranches

open LineCocycle LineCocycle.FiberPatch RealUpperAffine

variable {T M B E F G ι : Type*} [TopologicalSpace T] [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace B] [ChartedSpace ℂ B] [Group G] [MulAction G T]
  {p : T → M} {π : M → B} {b : B} {t : ℂ} {D : CoverBranches p G}
  {ρ : G →* RealUpperAffine} {Q : ι → LineCocycle.FiberPatch F π b (D.line E ρ)}
  {A : ∀ b, EmbeddedAtlas F E (π ⁻¹' {b})} (H : IsInoueFiberCover p A)
  {w : T → ℂ} {x : M}

include H in
theorem contMDiffAt_frame [Finite ι] (hr : HasExpansion ρ) (hcl : IsClosedMap π)
    (hw : ∀ᶠ c in 𝓝 b, letI := (A c).chartedSpace; D.SectionOn F (π ⁻¹' {c}) ρ w)
    (hQ : CoversAt Q (chartAt ℂ b b)) (hx : π x = b) {i : ι} (hi : x ∈ (Q i).domain) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (w ∘ D.lift (Q i).frame) x := by
  have hm := mem_chart_source ℂ b
  have hc := (chartAt ℂ b).continuousAt_symm hQ.1
  unfold ContinuousAt at hc
  rw [(chartAt ℂ b).left_inv hm] at hc
  let g (z : F × ℂ) := D.readings Q w z.2 i z.1
  have ha : AnalyticAt ℂ g ((Q i).chart.coord x) := by
    rw [(Q i).coord_eq hi.1 hx]
    refine ParametricCharts.analyticAt_of_affineSection (P := equations Q)
      (f := D.readings Q w) (analytic_offsets ρ) ?_ hi.2
    filter_upwards [hQ.eventually hcl, hc.eventually hw] with s hs hs'
    exact ⟨hs.covers, trivialKernel_of_inoue H hr hs, affineSectionAt_readings hs (A _) hs'⟩
  have hag : ContMDiffAt 𝓘(ℂ,F × ℂ) 𝓘(ℂ) ∞ g ((Q i).chart.coord x) :=
    contMDiffAt_iff_contDiffAt.mpr ha.contDiffAt
  apply (hag.comp x ((Q i).contMDiffAt_coord hi.1)).congr_of_eventuallyEq
  filter_upwards [(Q i).open_region.mem_nhds hi.1] with y hy
  change w _ = w (D.lift _ ((Q i).chart.coord.invFun ((Q i).chart.coord y)))
  rw [(Q i).inv_coord hy]

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ) ∞ B]
  (e : E ≃ₗ[ℂ] F × ℂ) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ π) (hpr : IsProperMap π)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) π x))

include H e hp hpr hd

theorem contMDiffAt_inoue_branch (hr : HasExpansion ρ)
    (hw : ∀ᶠ c in 𝓝 (π x), letI := (A c).chartedSpace; D.SectionOn F (π ⁻¹' {c}) ρ w)
    {j : M} (hj : x ∈ D.domain j) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (w ∘ D.lift j) x := by
  obtain ⟨I,Q,hQ⟩ := exists_finite_cover (π x) (D.line E ρ) e hp hpr (fun y _ ↦ hd y)
  obtain ⟨i,hi⟩ := hQ.2.2 x ((chartAt ℂ (π x)).left_inv (mem_chart_source _ _)).symm
  have ha := contMDiffAt_frame H hr hpr.isClosedMap hw hQ rfl hi
  let k := (Q i).frame
  have hk : x ∈ D.domain k := hi.1.2
  let a := ρ (D.change k j x)
  have hh : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ a.act (w (D.lift k y))) x :=
    (contMDiffAt_const.mul ha).add contMDiffAt_const
  apply hh.congr_of_eventuallyEq
  filter_upwards [(hp.continuous.continuousAt (x := x)).eventually hw,
    D.eventually_change hk hj, (D.domain k).isOpen.mem_nhds hk,
    (D.domain j).isOpen.mem_nhds hj] with y hs hy hyk hyj
  let := (A (π y)).chartedSpace
  have hz : p (D.lift k y) ∈ π ⁻¹' {π y} := by rw [D.right _ _ hyk]; exact rfl
  change w (D.lift j y) = (ρ (D.change k j x)).act (w (D.lift k y))
  rw [← D.change_smul hyk hyj,hs.equivariant _ hz,hy]

/-- On a neighborhood of any fiber, one action and one function on the
cover suffice. The function is holomorphic in every local branch. -/
theorem exists_inoue_coordinate (D : CoverBranches p G) (b : B) :
    ∃ (V : Opens B) (ρ : G →* RealUpperAffine) (w : T → ℂ), b ∈ V ∧ IsInoueAction ρ ∧
      (∀ c ∈ V, letI := (A c).chartedSpace; D.UpperOn F (π ⁻¹' {c}) ρ w) ∧
      ∀ i x, x ∈ D.domain i → π x ∈ V → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (w ∘ D.lift i) x := by
  obtain ⟨ρ,w,hr,hw⟩ := D.exists_upperOn_near H e hp hpr hd b
  obtain ⟨V,hV,ho,hb⟩ := mem_nhds_iff.mp hw
  refine ⟨⟨V,ho⟩,ρ,w,hb,hr,fun _ hc ↦ hV hc,fun i x hi hx ↦ ?_⟩
  apply contMDiffAt_inoue_branch H e hp hpr hd hr.hasExpansion _ hi
  filter_upwards [ho.mem_nhds hx] with c hc
  exact (hV hc).1

end ComplexGeometry.CoverBranches
