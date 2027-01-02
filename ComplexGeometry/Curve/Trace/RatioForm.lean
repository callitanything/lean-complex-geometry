module

public import ComplexGeometry.LineBundle.Section.Differential.CurveChart
import ComplexGeometry.Analysis.Residue.ResidueQuotient
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Basic
public import ComplexGeometry.Curve.Canonical.OneFormCoordinates

/-!
# The differential obtained by multiplying a form by a ratio of sections
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti.RiemannSurface

namespace LineCocycle

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {ι : Type*} {L : LineCocycle ℂ B ι}
variable (η : (canonicalLine ℂ B).sections) (v s : L.sections)

/-- A field of covectors with the indicated quotient on the complement
of the denominator's zeros. Values assigned at those zeros do not
enter its residues. -/
def ratioForm : OneForm B :=
  (oneFormCoefficients B).symm (fun b ↦ η.val b * (v.val b / s.val b))

theorem ratioForm_coeff (b : B) :
    (ratioForm η v s).coeff (chartAt ℂ b) =ᶠ[𝓝 (chartAt ℂ b b)]
      fun z ↦ sectionChart η b z * sectionChart v b z / sectionChart s b z := by
  have he := canonicalLine_coeff_oneForm (ratioForm η v s) b
  rw [ratioForm, LinearEquiv.apply_symm_apply] at he
  apply he.symm.trans
  filter_upwards [sectionChart_ratio v s b] with z hz
  dsimp only [comp_apply]
  rw [mul_div_assoc, hz]
  simp only [sectionChart, comp_apply, coeff, mul_assoc]
  rfl

theorem ratioForm_holomorphicAt {b : B} (hb : s.val b ≠ 0) :
    (ratioForm η v s).HolomorphicAt b := by
  apply (OneForm.holomorphicAt_def _ _).mpr
  apply AnalyticAt.congr _ (ratioForm_coeff η v s b).symm
  exact ((analyticAt_sectionChart η b).fun_mul (analyticAt_sectionChart v b)).div
    (analyticAt_sectionChart s b) (by rwa [sectionChart_center])

theorem ratioForm_residue {b : B} (hb : s.val b = 0) (hd : sectionDifferential s b 1 ≠ 0) :
    (ratioForm η v s).residue b = η.val b * v.val b / sectionDifferential s b 1 := by
  rw [OneForm.residue_def]
  have hh := residue_of_simple_denominator
    ((analyticAt_sectionChart η b).fun_mul (analyticAt_sectionChart v b))
    (analyticAt_sectionChart s b) (by rwa [sectionChart_center])
    (by rwa [deriv_sectionChart]) ((ratioForm_coeff η v s b).filter_mono nhdsWithin_le_nhds)
  simpa only [sectionChart_center, deriv_sectionChart] using hh

end LineCocycle

end ComplexGeometry
