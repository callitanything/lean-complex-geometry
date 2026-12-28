module

public import SeveralComplexVariables.AnalyticGerm
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Vertical derivative of the power base change equation
-/

@[expose] public noncomputable section

open Function Filter Set SeveralComplexVariables SeveralComplexVariables.AnalyticGerm
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x : E} {z : ℂ} {f : E → ℂ} {m : ℕ}

/-- The equation of the power base change in a product chart. -/
def powerEquation {V : Type*} (g : V → ℂ) (n : ℕ) (p : V × ℂ) : ℂ :=
  p.2 ^ n - g p.1

theorem analyticAt_powerEquation (hf : AnalyticAt ℂ f x) (m : ℕ) (z : ℂ) :
    AnalyticAt ℂ (powerEquation f m) (x, z) := by
  exact (analyticAt_snd.pow m).sub (hf.comp analyticAt_fst)

theorem eventually_fderiv_powerEquation (hf : AnalyticAt ℂ f x) (m : ℕ) (z : ℂ) :
    ∀ᶠ p in 𝓝 (x, z),
      fderiv ℂ (powerEquation f m) p (0, 1) = (m : ℂ) * p.2 ^ (m - 1) := by
  filter_upwards [(continuous_fst.tendsto (x, z)).eventually hf.eventually_analyticAt] with p hp
  have hf' := hp.differentiableAt.hasFDerivAt.comp p
    (hasFDerivAt_fst (𝕜 := ℂ) (E := E) (F := ℂ))
  have hs := (hasFDerivAt_snd (𝕜 := ℂ) (E := E) (F := ℂ) (p := p)).pow m
  have he : HasFDerivAt (powerEquation f m) _ p := hs.sub hf'
  rw [he.fderiv]
  simp [nsmul_eq_mul]

end ComplexGeometry
