module

public import ComplexGeometry.Manifold.Immersion.AffineSlice
public import ComplexGeometry.Analysis.Gluing.Charts.AffineChartLimit
public import ComplexGeometry.Fibration.Section.Chart.FiberTransitions
public import ComplexGeometry.Fibration.Section.Chart.FiniteFiberCover
public import ComplexGeometry.LineBundle.Affine.CoverLine
public import ComplexGeometry.Manifold.Embedding.EmbeddedAtlas
import ComplexGeometry.Fibration.Section.Chart.FiberReading

/-!
# Reading an affine section in a finite cover of a regular fiber

Use the patches of the line given by the slope. The extra term on
an overlap is the displacement of the same change of lift.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.CoverBranches

open LineCocycle LineCocycle.FiberPatch

variable {T M B E F G ι : Type*} [TopologicalSpace T] [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace B] [ChartedSpace ℂ B] [Group G] [MulAction G T]
  {p : T → M} {π : M → B} {b : B} {t : ℂ} {D : CoverBranches p G}
  {ρ : G →* RealUpperAffine} {Q : ι → LineCocycle.FiberPatch F π b (D.line E ρ)}

def offsets (D : CoverBranches p G) (Q : ι → FiberPatch F π b (D.line E ρ))
    (σ : G →* RealUpperAffine) (i j : ι) (z : F × ℂ) :=
  D.offset σ (Q j).frame (Q i).frame ((Q i).chart.coord.invFun z)

def readings (D : CoverBranches p G) (Q : ι → FiberPatch F π b (D.line E ρ))
    (f : T → ℂ) (t : ℂ) (i : ι) (w : F) :=
  f (D.lift (Q i).frame ((Q i).chart.coord.invFun (w,t)))

theorem analytic_offsets (σ : G →* RealUpperAffine) (i j : ι) :
    AnalyticOnNhd ℂ (D.offsets Q σ i j) ((equations Q).overlap i j) := by
  intro z hz
  have ht := (Q i).contMDiffAt_inv hz.1
  have he : D.offsets Q σ i j =ᶠ[𝓝 z] fun _ ↦ D.offsets Q σ i j z :=
    ht.continuousAt.eventually (D.eventually_offset σ hz.2.1.2 hz.1.2.2)
  exact analyticAt_const.congr he.symm

omit [FiniteDimensional ℂ F] in
theorem readings_at_coord (ht : t ∈ (chartAt ℂ b).target) {x : M} (hx : π x = (chartAt ℂ b).symm t)
    (f : T → ℂ) {i : ι} (hi : x ∈ (Q i).region) :
    D.readings Q f t i ((Q i).chart.coord x).1 = f (D.lift (Q i).frame x) := by
  unfold readings
  rw [← (Q i).coord_eq_of_proj hi ht hx, (Q i).inv_coord hi]

variable {f : T → ℂ}

theorem analyticAt_readings (A : EmbeddedAtlas F E (π ⁻¹' {(chartAt ℂ b).symm t}))
    (i : ι) {w : F} (hz : (w,t) ∈ (Q i).target) :
    letI := A.chartedSpace
    D.SectionOn F (π ⁻¹' {(chartAt ℂ b).symm t}) ρ f →
      AnalyticAt ℂ (D.readings Q f t i) w := by
  classical
  let := A.chartedSpace
  let := A.isManifold
  intro hf
  let S := π ⁻¹' {(chartAt ℂ b).symm t}
  let u (y : F) := (Q i).chart.coord.invFun (y,t)
  let x : S := ⟨u w, (Q i).proj_inv hz⟩
  let v : F → S := fun y ↦ if h : (y,t) ∈ (Q i).target then ⟨u y,(Q i).proj_inv h⟩ else x
  have he (y : F) (hy : (y,t) ∈ (Q i).target) : (v y).val = u y := by simp [v,hy]
  have hi : ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ,F × ℂ) ∞ (fun y ↦ (y,t)) w :=
    contMDiffAt_id.prodMk_space contMDiffAt_const
  have hm : ∀ᶠ y in 𝓝 w, (y,t) ∈ (Q i).target :=
    hi.continuousAt.preimage_mem_nhds ((Q i).open_target.mem_nhds hz)
  have hv : ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ,F) ∞ v w :=
    A.contMDiffAt_iff.mpr ((((Q i).contMDiffAt_inv hz).comp w hi).congr_of_eventuallyEq
      (hm.mono he))
  have hb := hf.contMDiffAt_branch (i := (Q i).frame) (v w) (by rw [he w hz]; exact hz.2.2)
  apply analyticAt_model
  apply (hb.comp w hv).congr_of_eventuallyEq
  filter_upwards [hm] with y hy
  exact congrArg (fun m ↦ f (D.lift (Q i).frame m)) (he y hy).symm

theorem affineSectionAt_readings (h : CoversAt Q t)
    (A : EmbeddedAtlas F E (π ⁻¹' {(chartAt ℂ b).symm t})) :
    letI := A.chartedSpace
    D.SectionOn F (π ⁻¹' {(chartAt ℂ b).symm t}) ρ f →
      (equations Q).AffineSectionAt (D.offsets Q ρ) t (D.readings Q f t) := by
  let := A.chartedSpace
  intro hf
  refine ⟨fun i w hw ↦ analyticAt_readings A i (h.2.1 i w hw) hf,?_⟩
  intro i j w hw ho
  let x := (Q i).chart.coord.invFun (w,t)
  have hi : x ∈ D.domain (Q i).frame := ho.1.2.2
  have hj : x ∈ (Q j).region := ho.2.1
  have he : π x = (chartAt ℂ b).symm t := (Q i).proj_inv ho.1
  have hz : p (D.lift (Q j).frame x) ∈ π ⁻¹' {(chartAt ℂ b).symm t} := by
    rw [D.right _ _ hj.2]
    exact he
  let a := ρ (D.change (Q j).frame (Q i).frame x)
  change f (D.lift (Q i).frame x) - (a.a : ℂ) *
    D.readings Q f t j ((Q j).chart.coord x).1 = (a.b : ℂ)
  rw [readings_at_coord h.1 he f hj, ← D.change_smul hj.2 hi,hf.equivariant _ hz]
  exact add_sub_cancel_left _ _

end ComplexGeometry.CoverBranches
