module

public import ComplexGeometry.Fibration.Section.Chart.FiberTransitions
public import ComplexGeometry.LineBundle.Pullback.Basic
public import ComplexGeometry.Manifold.Embedding.EmbeddedAtlas

/-!
# Reading fiber sections in a fixed system of patches

Use a coefficient in the chosen frame, not the possibly discontinuous
preferred-frame value of the section. Only the slice of the chart
inverse through the corresponding fiber is used.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.FiberPatch

variable {E F M B κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : M → B} {b c : B} {L : LineCocycle E M κ}

variable (Q : FiberPatch F p b L) {t : ℂ} {w : F} {S : Set M}

/-- Coefficients of a function in the preferred frames along a slice.
The dummy value off the slice does not enter comparisons. -/
def read (t : ℂ) (f : S → ℂ) (w : F) : ℂ := by
  classical
  let x := Q.chart.coord.invFun (w, t)
  exact if h : x ∈ S then L.factor (L.indexAt x) Q.frame x * f ⟨x, h⟩ else 0

theorem read_eq [ChartedSpace F S]
    (hv : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (Subtype.val : S → M)) (f : S → ℂ)
    {x : S} (h : Q.chart.coord.invFun (w, t) = x.val) :
    Q.read t f w = (L.pullback hv).coeff f Q.frame x := by
  unfold read
  dsimp only
  rw [h, dite_eq_left x.property]
  rfl

theorem coord_eq_of_proj {x : M} (hx : x ∈ Q.region) (ht : t ∈ (chartAt ℂ b).target)
    (he : p x = (chartAt ℂ b).symm t) :
    Q.chart.coord x = ((Q.chart.coord x).1, t) :=
  Prod.ext rfl ((Q.chart.proj x hx.1).trans ((congrArg (chartAt ℂ b) he).trans
    ((chartAt ℂ b).right_inv ht)))

theorem read_coord [ChartedSpace F S]
    (hv : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (Subtype.val : S → M)) (f : S → ℂ)
    {x : S} (hx : x.val ∈ Q.region) (ht : t ∈ (chartAt ℂ b).target)
    (he : p x.val = (chartAt ℂ b).symm t) :
    Q.read t f (Q.chart.coord x.val).1 = (L.pullback hv).coeff f Q.frame x := by
  apply Q.read_eq hv
  rw [← Q.coord_eq_of_proj hx ht he, Q.inv_coord hx]

variable [FiniteDimensional ℂ F]

theorem analyticAt_read (A : EmbeddedAtlas F E (p ⁻¹' {(chartAt ℂ b).symm t}))
    (hz : (w, t) ∈ Q.target) :
    letI := A.chartedSpace
    ∀ s : (L.pullback A.contMDiff_val).sections, AnalyticAt ℂ (Q.read t s.val) w := by
  classical
  let := A.chartedSpace
  intro s
  let T := p ⁻¹' {(chartAt ℂ b).symm t}
  let y : F → M := fun u ↦ Q.chart.coord.invFun (u, t)
  let x : T := ⟨y w, Q.proj_inv hz⟩
  let v : F → T := fun u ↦ if h : (u, t) ∈ Q.target then ⟨y u, Q.proj_inv h⟩ else x
  have hv (u : F) (hu : (u, t) ∈ Q.target) : (v u).val = y u := by simp [v, hu]
  have hall : ∀ᶠ u in 𝓝 w, (u, t) ∈ Q.target :=
    (show ContinuousAt (fun u ↦ (u, t)) w from continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
      (Q.open_target.mem_nhds hz)
  have hv' : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ v w := by
    apply A.contMDiffAt_iff.mpr
    have hi : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F × ℂ) ∞ (fun u ↦ (u, t)) w :=
      contMDiffAt_id.prodMk_space contMDiffAt_const
    exact ((Q.contMDiffAt_inv hz).comp w hi).congr_of_eventuallyEq (hall.mono hv)
  have hmem : v w ∈ (L.pullback A.contMDiff_val).domain Q.frame := by
    change (v w).val ∈ L.domain Q.frame
    rw [hv w hz]
    exact hz.2.2
  have hc := (((L.pullback A.contMDiff_val).mem_sections_iff.mp s.property) Q.frame _ hmem).contMDiffAt
    (((L.pullback A.contMDiff_val).domain Q.frame).isOpen.mem_nhds hmem)
  apply analyticAt_model
  apply (hc.comp w hv').congr_of_eventuallyEq
  filter_upwards [hall] with u hu
  exact Q.read_eq A.contMDiff_val s.val (hv u hu).symm

theorem sectionAt_read {ι : Type*} {Q : ι → FiberPatch F p b L}
    (ht : t ∈ (chartAt ℂ b).target) (hv : ∀ i, (Q i).Valid t)
    (A : EmbeddedAtlas F E (p ⁻¹' {(chartAt ℂ b).symm t})) :
    letI := A.chartedSpace
    ∀ s : (L.pullback A.contMDiff_val).sections,
      (equations Q).SectionAt t (fun i ↦ (Q i).read t s.val) := by
  let := A.chartedSpace
  intro s
  refine ⟨fun i w hw ↦ (Q i).analyticAt_read A (hv i w hw) s, ?_⟩
  intro i j w hw h
  have hz := hv i w hw
  let x : ↥(p ⁻¹' {(chartAt ℂ b).symm t}) :=
    ⟨(Q i).chart.coord.invFun (w, t), (Q i).proj_inv hz⟩
  have hj : x.val ∈ (Q j).domain := h.2
  change (Q i).read t s.val w - L.factor (Q j).frame (Q i).frame x.val *
    (Q j).read t s.val ((Q j).chart.coord x.val).1 = 0
  rw [(Q i).read_eq A.contMDiff_val s.val (x := x) rfl,
    (Q j).read_coord A.contMDiff_val s.val hj.1 ht x.property, sub_eq_zero]
  exact (L.pullback A.contMDiff_val).coeff_change s.val hj.1.2 hz.2.2

omit [FiniteDimensional ℂ F] in
theorem read_smul (f : S → ℂ) (z : ℂ) :
    Q.read t (z • f) w = z * Q.read t f w := by
  unfold read
  dsimp only
  split
  · simp [mul_left_comm]
  · simp

omit [FiniteDimensional ℂ F] in
theorem read_zero : Q.read t (0 : S → ℂ) w = 0 := by
  unfold read
  dsimp only
  split <;> simp

end ComplexGeometry.LineCocycle.FiberPatch
