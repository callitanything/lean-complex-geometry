module

import ComplexGeometry.Analysis.Hypersurface.Graph.PowerEquationPrime
import ComplexGeometry.Analysis.Hypersurface.Reduced.ReducedGerm
public import ComplexGeometry.Analysis.Hypersurface.Graph.PowerEquation
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import SeveralComplexVariables.AnalyticGerm.Factorization

/-!
# Reducedness of the power base change away from identically zero germs
-/

public section

open Function Filter Set SeveralComplexVariables SeveralComplexVariables.AnalyticGerm
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x : E} {z : ℂ} {f : E → ℂ} {m : ℕ}

variable [FiniteDimensional ℂ E]

theorem squarefree_powerEquation (hf : AnalyticAt ℂ f x)
    (hn : ∃ᶠ y in 𝓝 x, f y ≠ 0) (hm : 0 < m) (z : ℂ) :
    Squarefree (ofAnalyticAt _ (analyticAt_powerEquation hf m z)) := by
  let hF := analyticAt_powerEquation hf m z
  have hd : AnalyticAt ℂ (fun p : E × ℂ ↦ fderiv ℂ (powerEquation f m) p (0, 1)) (x, z) :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : E × ℂ)).analyticAt _).comp hF.fderiv
  have hexp : AnalyticAt ℂ (fun p : E × ℂ ↦ (m : ℂ) * p.2 ^ (m - 1)) (x, z) :=
    analyticAt_const.mul (analyticAt_snd.pow (m - 1))
  have heq : ofAnalyticAt _ hd = ofAnalyticAt _ hexp :=
    ofAnalyticAt_eq_iff.mpr (eventually_fderiv_powerEquation hf m z)
  have hc : IsUnit (ofAnalyticAt (fun _ : E × ℂ ↦ (m : ℂ))
      (x := (x, z)) analyticAt_const) := by
    apply (SeveralComplexVariables.AnalyticGerm.isUnit_iff _).mpr
    change (m : ℂ) ≠ 0
    exact_mod_cast hm.ne'
  have hr := (isRelPrime_snd_powerEquation hf hn hm z).pow_left (m := m - 1)
  intro a ha
  have hdiv := dvd_fderiv_of_sq_dvd hF ha (0, 1) hd
  rw [heq] at hdiv
  have hdiv' : a ∣ (ofAnalyticAt (Prod.snd : E × ℂ → ℂ)
      (x := (x, z)) analyticAt_snd) ^ (m - 1) := by
    apply hc.dvd_mul_left.mp
    change a ∣ ofAnalyticAt ((fun _ : E × ℂ ↦ (m : ℂ)) * (Prod.snd : E × ℂ → ℂ) ^ (m - 1)) _ at hdiv
    rw [ofAnalyticAt_mul _ _ analyticAt_const (analyticAt_snd.pow _),
      ofAnalyticAt_pow _ analyticAt_snd] at hdiv
    exact hdiv
  exact hr hdiv' (dvd_trans (dvd_mul_right a a) ha)

end ComplexGeometry
