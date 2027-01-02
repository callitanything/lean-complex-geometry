module

public import ComplexGeometry.Sheaf.Duality.TopTrace
import ComplexGeometry.Curve.Residue.Trace.Residue
public import ComplexGeometry.Curve.SerreDuality.Naturality

/-!
# Top-form trace on a compact curve

On a compact connected Hausdorff complex curve, the integral trace on the first
cohomology of holomorphic one-forms is $-2\pi i$ times the residue trace after
identifying one-forms with the canonical line by evaluation on $1$. The curve lies in
`Type` for the sheaves of holomorphic forms and their cohomology. The identification
itself does not require compactness, separation, or connectedness.
-/

public noncomputable section

open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.LineCocycle
open TopologicalSpace CategoryTheory Opposite
open scoped Manifold ContDiff Real

namespace ComplexGeometry.SerreDuality

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]

/-- Evaluation of a holomorphic one-form on $1$ identifies it with the canonical line. -/
@[expose] def curveTopIso : HolomorphicForm.moduleSheaf ℂ M 1 ≅ (canonicalLine ℂ M).moduleSheaf :=
  HolomorphicForm.topIso M (coordinateBasis (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm)

/-- The curve identification evaluates in the standard one-dimensional coordinates. -/
theorem curveTopIso_eq : curveTopIso M = HolomorphicForm.topIso M
    (coordinateBasis (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm) := by
  unfold curveTopIso
  rfl

/-- The curve identification evaluates a holomorphic one-form on $1$. -/
theorem curveTopIso_hom_app (U : Opens M) (s : HolomorphicForm.sections ℂ 1 U) (x : U) :
    ((curveTopIso M).hom.val.app (op U) s).val x = s.val x ![1] := by
  rw [curveTopIso_eq, HolomorphicForm.topIso_hom_app]
  change HolomorphicForm.topEquiv
    (coordinateBasis (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm) (s.val x) = _
  rw [HolomorphicForm.topEquiv_apply]
  congr 1
  funext i
  fin_cases i
  have h := congrFun (coordinateBasis_apply
    (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm 0) 0
  change coordinateBasis (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm 0 = 1 at h
  exact h

/-- The induced equivalence from one-form cohomology to canonical-line cohomology. -/
def curveTopCohomologyEquiv (q : ℕ) :
    moduleCohomology (HolomorphicForm.moduleSheaf ℂ M 1) q ≃ₗ[ℂ]
      (canonicalLine ℂ M).cohomology q := moduleCohomologyEquiv q (curveTopIso M)

/-- The cohomology equivalence is induced by evaluation on $1$. -/
theorem curveTopCohomologyEquiv_apply (q : ℕ)
    (x : moduleCohomology (HolomorphicForm.moduleSheaf ℂ M 1) q) :
    curveTopCohomologyEquiv M q x = moduleCohomologyMap q (curveTopIso M).hom x := by
  unfold curveTopCohomologyEquiv moduleCohomologyEquiv
  rfl

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- On a compact connected Hausdorff complex curve, the top-form trace is
$-2\pi i$ times the residue trace after evaluation on $1$. -/
theorem topTrace_eq_serreTrace
    (x : moduleCohomology (HolomorphicForm.moduleSheaf ℂ M 1) 1) :
    topTrace ℂ M (Module.finrank_self ℂ) x = -(2 * Real.pi * Complex.I) * serreTrace M (curveTopCohomologyEquiv M 1 x) := by
  let e := (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  have hd : Module.finrank_self ℂ = e.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun ℂ) := Subsingleton.elim _ _
  rw [hd, topTrace_eq_canonicalTrace ℂ M e x, canonicalTrace_eq_serreTrace (M := M) e]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [curveTopCohomologyEquiv_apply]
  change (-(2 * Real.pi * Complex.I * (1 : ℂ))) * _ = _
  simp only [mul_one]
  rfl

end ComplexGeometry.SerreDuality
