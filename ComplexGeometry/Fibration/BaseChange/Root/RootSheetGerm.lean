module

public import ComplexGeometry.LineBundle.Root.Presentation.Basic
public import ComplexGeometry.Fibration.BaseChange.Parameter.RootParameter
public import ComplexGeometry.LineBundle.Root.Presentation.Projection
public import ComplexGeometry.Manifold.Chart.ChartFunctions
public import ComplexGeometry.Fibration.BaseChange.Root.RootBranches
public import ComplexGeometry.Manifold.Germ.AnalyticChart
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.TypeStar
import ComplexGeometry.Manifold.Covering.Lift.LocalLift

/-!
# Local root functions indexed by the points of the cover
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {f : M → ℂ} (D : RootPresentation E f)
  [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Sheet labels are the actual points of the cover above the chosen base point. -/
abbrev Sheet (x : M) := {r : D.Cover // D.projection r = x}

/-- Only the sheets taking the prescribed second coordinate pass through the point. -/
abbrev Branch (x : M) (z : ℂ) := {i : D.Sheet x // D.parameter i.val = z}

omit [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem finite_sheet (x : M) : Finite (D.Sheet x) := by
  apply Nat.finite_of_card_ne_zero
  rw [D.card_projection x]
  exact D.positive.ne'

/-- The root parameter along the inverse branch through a given sheet, in a chart. -/
def branchAt (x : M) (i : D.Sheet x) : E → ℂ :=
  D.parameter ∘ (D.isLocalDiffeomorph_projection i.val).localInverse ∘ (chartAt E x).symm

omit [T2Space M] in
theorem branchAt_center (x : M) (i : D.Sheet x) :
    D.branchAt x i (chartAt E x x) = D.parameter i.val := by
  change D.parameter ((D.isLocalDiffeomorph_projection i.val).localInverse
    ((chartAt E x).symm (chartAt E x x))) = _
  have hh : (D.isLocalDiffeomorph_projection i.val).localInverse x = i.val := by
    simpa only [i.property] using (D.isLocalDiffeomorph_projection i.val).localInverse_left_inv
      (D.isLocalDiffeomorph_projection i.val).localInverse_mem_target
  rw [(chartAt E x).left_inv (mem_chart_source E x), hh]

omit [T2Space M] in
theorem analyticAt_branchAt [FiniteDimensional ℂ E] (x : M) (i : D.Sheet x) :
    AnalyticAt ℂ (D.branchAt x i) (chartAt E x x) := by
  change AnalyticAt ℂ ((D.parameter ∘ (D.isLocalDiffeomorph_projection i.val).localInverse) ∘
    (chartAt E x).symm) (chartAt E x x)
  apply (analyticAt_symm_chart_iff x (mem_chart_source E x)).mpr
  have hleft := (D.isLocalDiffeomorph_projection i.val).localInverse_left_inv
    (D.isLocalDiffeomorph_projection i.val).localInverse_mem_target
  have hinv : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞
      (D.isLocalDiffeomorph_projection i.val).localInverse x := by
    simpa only [← i.property] using (D.isLocalDiffeomorph_projection i.val).contMDiffAt_localInverse
  have hpar : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ D.parameter
      ((D.isLocalDiffeomorph_projection i.val).localInverse x) := by
    simpa only [← i.property, hleft] using D.contMDiff_parameter i.val
  exact hpar.comp x hinv

end RootPresentation

end ComplexGeometry
