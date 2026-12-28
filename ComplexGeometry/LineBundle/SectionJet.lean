module

public import ComplexGeometry.LineBundle.VanishingOrder
public import ComplexGeometry.LineBundle.PointEvaluation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Local derivatives of a section in one fixed frame

Both the chart and the frame are fixed at the evaluation point.
The list of derivatives depends on these choices. Its simultaneous
vanishing is characterized by the intrinsic order of the section.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CurveDivisor
open scoped ENat

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {ι : Type*} (L : LineCocycle ℂ B ι)

private theorem analyticAt_fixedCoeff (s : L.sections) (b : B) :
    AnalyticAt ℂ (L.coeff s.val (L.indexAt b) ∘ (chartAt ℂ b).symm) (chartAt ℂ b b) := by
  apply (analyticAt_symm_curveChart_iff b (mem_chart_source ℂ b)).mpr
  exact (L.mem_sections_iff_at_index.mp s.property) b

/-- Derivatives without factorial denominators in the chart and frame chosen at `b`. -/
def jetDerivative (b : B) (n : ℕ) : L.sections →ₗ[ℂ] ℂ where
  toFun s := iteratedDeriv n (L.coeff s.val (L.indexAt b) ∘ (chartAt ℂ b).symm)
    (chartAt ℂ b b)
  map_add' := by
    intro s t
    have he : L.coeff (s + t).val (L.indexAt b) ∘ (chartAt ℂ b).symm =
        (L.coeff s.val (L.indexAt b) ∘ (chartAt ℂ b).symm) +
          (L.coeff t.val (L.indexAt b) ∘ (chartAt ℂ b).symm) := by
      funext z
      simp [coeff, mul_add]
    rw [he, iteratedDeriv_add (analyticAt_fixedCoeff L s b).contDiffAt
      (analyticAt_fixedCoeff L t b).contDiffAt]
  map_smul' := by
    intro c s
    have he : L.coeff (c • s).val (L.indexAt b) ∘ (chartAt ℂ b).symm =
        c • (L.coeff s.val (L.indexAt b) ∘ (chartAt ℂ b).symm) := by
      funext z
      simp [coeff, mul_comm, mul_assoc]
    rw [he, iteratedDeriv_const_smul (analyticAt_fixedCoeff L s b).contDiffAt]
    rfl

theorem jetDerivative_zero (b : B) : L.jetDerivative b 0 = L.evaluate b := by
  ext s
  change (L.coeff s.val (L.indexAt b)) ((chartAt ℂ b).symm (chartAt ℂ b b)) = s.val b
  rw [(chartAt ℂ b).left_inv (mem_chart_source ℂ b), L.coeff_indexAt]

theorem le_vanishingOrder_iff_jetDerivative (s : L.sections) (b : B) (m : ℕ) :
    (m : ℕ∞) ≤ L.vanishingOrder s b ↔ ∀ i < m, L.jetDerivative b i s = 0 := by
  change (m : ℕ∞) ≤ analyticOrderAt
    (L.coeff s.val (L.indexAt b) ∘ (chartAt ℂ b).symm) (chartAt ℂ b b) ↔ _
  exact natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analyticAt_fixedCoeff L s b)

theorem vanishingOrder_eq_iff_jetDerivative (s : L.sections) (b : B) (m : ℕ) :
    L.vanishingOrder s b = (m : ℕ∞) ↔
      (∀ i < m, L.jetDerivative b i s = 0) ∧ L.jetDerivative b m s ≠ 0 := by
  change analyticOrderAt (L.coeff s.val (L.indexAt b) ∘ (chartAt ℂ b).symm)
    (chartAt ℂ b b) = (m : ℕ∞) ↔ _
  exact analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (analyticAt_fixedCoeff L s b)

end ComplexGeometry.LineCocycle
