module

public import ComplexGeometry.LineBundle.Section.Differential.CurveChart
public import ComplexGeometry.Curve.Canonical.OneFormCoordinates

/-!
# Pointwise scalar multiples of a holomorphic differential
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti.RiemannSurface

namespace LineCocycle

variable {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  {x : C} (η : (canonicalLine ℂ C).sections)

/-- A holomorphic differential multiplied pointwise by an arbitrary scalar. -/
def scalarForm (u : C → ℂ) : OneForm C :=
  (oneFormCoefficients C).symm (fun y ↦ η.val y * u y)

theorem scalarForm_coeff (u : C → ℂ) (x : C) :
    (scalarForm η u).coeff (chartAt ℂ x) =ᶠ[𝓝 (chartAt ℂ x x)]
      fun z ↦ sectionChart η x z * u ((chartAt ℂ x).symm z) := by
  have he := canonicalLine_coeff_oneForm (scalarForm η u) x
  rw [scalarForm, LinearEquiv.apply_symm_apply] at he
  apply he.symm.trans
  filter_upwards with z
  simp only [sectionChart,comp_apply,coeff,mul_assoc]
  rfl

theorem scalarForm_holomorphicAt {u : C → ℂ} (h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ u x) :
    (scalarForm η u).HolomorphicAt x := by
  apply (OneForm.holomorphicAt_def _ _).mpr
  apply AnalyticAt.congr _ (scalarForm_coeff η u x).symm
  exact (analyticAt_sectionChart η x).fun_mul
    ((analyticAt_symm_curveChart_iff x (mem_chart_source ℂ x)).mpr h)

end LineCocycle

end ComplexGeometry
