module

public import ComplexGeometry.Manifold.Canonical.Section.Power
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Manifold.Germ.AnalyticChart
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas

/-!
# Determinants of changes of coordinates
-/

@[expose] public section

open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory Opposite
noncomputable section

namespace ComplexGeometry.ANNSComparison

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
theorem det_in_transferred_chart (p q x : M) (hp : x ∈ (chartAt E p).source)
    (hq : x ∈ (chartAt E q).source) :
    LinearMap.det (fderiv ℂ (e ∘ (chartAt E p ∘ (chartAt E q).symm) ∘ e.symm)
      (e (chartAt E q x))).toLinearMap = transition E p q x := by
  let g := chartAt E p ∘ (chartAt E q).symm
  let y := chartAt E q x
  have hd : DifferentiableAt ℂ g y := (analyticAt_change_chart hq hp).differentiableAt
  have h0 : HasFDerivAt g (fderiv ℂ g y) (e.symm (e y)) := by
    rw [e.symm_apply_apply]
    exact hd.hasFDerivAt
  have hy := h0.comp (e y) e.symm.hasFDerivAt
  have hh := e.hasFDerivAt.comp (e y) hy
  rw [hh.fderiv]
  have hdet := LinearMap.det_conj (fderiv ℂ g y).toLinearMap e.toLinearEquiv
  unfold transition
  rw [tangentCoordChange_def, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  exact hdet

end ComplexGeometry.ANNSComparison
