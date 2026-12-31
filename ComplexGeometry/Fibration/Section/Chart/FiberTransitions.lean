module

public import ComplexGeometry.Analysis.Cauchy.ParameterDivision
public import ComplexGeometry.Analysis.Gluing.Charts.ParametricCharts
public import ComplexGeometry.Fibration.Section.Chart.FiberPatch

/-!
# Gluing equations from submersion charts

The change of frame reads coefficients from patch j in patch i.
Its multiplier therefore goes from the frame of j to that of i,
whereas the coordinate change goes from i to j.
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

theorem analyticAt_model {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [FiniteDimensional ℂ G] [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {u : G → H} {z : G} (h : ContMDiffAt 𝓘(ℂ, G) 𝓘(ℂ, H) ∞ u z) :
    AnalyticAt ℂ u z := by
  have h₁ : ContDiffAt ℂ 1 u z := (contMDiffAt_iff_contDiffAt.mp h).of_le (by simp)
  exact DifferentiableOn.analyticAt_of_finiteDimensional
    (s := {y | ContDiffAt ℂ 1 u y}) (fun _ hy ↦
      ((show ContDiffAt ℂ 1 u _ from hy).differentiableAt (by simp)).differentiableWithinAt)
    (h₁.eventually (by simp))

variable (Q R : FiberPatch F p b L)

def overlap : Set (F × ℂ) := Q.target ∩ Q.chart.coord.invFun ⁻¹' R.domain

theorem open_overlap : IsOpen (Q.overlap R) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  exact inter_mem (Q.open_target.mem_nhds hz.1)
    ((Q.contMDiffAt_inv hz.1).continuousAt.preimage_mem_nhds (R.open_domain.mem_nhds hz.2))

theorem mem_overlap {x : M} (hx : x ∈ Q.region) (hx' : x ∈ R.domain) :
    Q.chart.coord x ∈ Q.overlap R := by
  refine ⟨Q.mem_target hx, ?_⟩
  change Q.chart.coord.invFun (Q.chart.coord x) ∈ R.domain
  rwa [Q.inv_coord hx]

theorem contMDiffAt_vertical {x : M} (hx : x ∈ Q.region) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ (Prod.fst ∘ Q.chart.coord) x :=
  (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst).comp x (Q.contMDiffAt_coord hx)

variable [FiniteDimensional ℂ F]

theorem analytic_coord :
    AnalyticOnNhd ℂ (fun z ↦ (R.chart.coord (Q.chart.coord.invFun z)).1) (Q.overlap R) := by
  intro z hz
  let := FiniteDimensional.completeSpace ℂ F
  exact analyticAt_model ((R.contMDiffAt_vertical hz.2.1).comp z (Q.contMDiffAt_inv hz.1))

theorem analytic_factor :
    AnalyticOnNhd ℂ (L.factor R.frame Q.frame ∘ Q.chart.coord.invFun) (Q.overlap R) := by
  intro z hz
  have h : Q.chart.coord.invFun z ∈ (L.domain R.frame : Set M) ∩ (L.domain Q.frame : Set M) :=
    ⟨hz.2.1.2, hz.1.2.2⟩
  have ht := (L.regular R.frame Q.frame _ h).contMDiffAt
    (((L.domain R.frame).isOpen.inter (L.domain Q.frame).isOpen).mem_nhds h)
  exact analyticAt_model (ht.comp z (Q.contMDiffAt_inv hz.1))

/-- Gluing equations for coefficients in a fixed finite cover. -/
def equations {ι : Type*} (A : ι → FiberPatch F p b L) : ParametricCharts ι F where
  K i := (A i).K
  compact i := (A i).compact
  overlap i j := (A i).overlap (A j)
  isOpen_overlap i j := (A i).open_overlap (A j)
  coord i j z := ((A j).chart.coord ((A i).chart.coord.invFun z)).1
  factor i j := L.factor (A j).frame (A i).frame ∘ (A i).chart.coord.invFun
  mem_interior _ _ _ hz := hz.2.2
  analytic_coord i j := (A i).analytic_coord (A j)
  analytic_factor i j := (A i).analytic_factor (A j)

end ComplexGeometry.LineCocycle.FiberPatch
