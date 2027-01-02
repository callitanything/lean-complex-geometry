module

public import Mathlib.Analysis.Analytic.Constructions
public import ComplexGeometry.Analysis.Cousin.AffinePartition
public import ComplexGeometry.Analysis.Cousin.GrowthPartition

/-!
# Linear transition functions and the normal quotient along a rational curve

The tangent and normal frames over the affine chart have weights minus two
and one. No global splitting of the tangent sequence is assumed.
-/

@[expose] public noncomputable section

open Function Filter Set TauCeti Metric MeasureTheory
open scoped Topology ComplexConjugate ContDiff

namespace ComplexGeometry.ProjectiveGrowth

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {A : Cover ι} {z : ℂ} {i j : ι}

/-- Holomorphic transition operators in uniformly bounded local frames. -/
structure LinearPatches (A : Cover ι) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] where
  move : ι → ι → ℂ → V →ₗ[ℂ] V
  chain : ∀ {i j k z}, z ∈ A.U i → z ∈ A.U j → z ∈ A.U k →
    ∀ v, move i j z (move j k z v) = move i k z v
  analytic : ∀ {i j z}, z ∈ A.U i → z ∈ A.U j →
    ∀ {f : ℂ → V}, AnalyticAt ℂ f z → AnalyticAt ℂ (fun w ↦ move i j w (f w)) z
  bound : ℝ
  pos : 1 ≤ bound
  norm : ∀ {i j z}, z ∈ A.U i → z ∈ A.U j → ∀ v, ‖move i j z v‖ ≤ bound * ‖v‖

namespace LinearPatches

variable (J : LinearPatches A V)

/-- Additive cocycles expressed in the source of the first index. -/
structure IsCocycle (c : ι → ι → ℂ → V) : Prop where
  analytic : ∀ {i j z}, z ∈ A.U i → z ∈ A.U j → AnalyticAt ℂ (c i j) z
  add : ∀ {i j k z}, z ∈ A.U i → z ∈ A.U j → z ∈ A.U k →
    c i j z + J.move i j z (c j k z) = c i k z

/-- Frames for the subline and quotient, with local lift and left inverse.
Both estimates involving the weight are written without division. -/
structure NegativeNormal where
  tangent : ι → ℂ → V
  lift : ι → ℂ → V
  along : ι → ℂ → V →ₗ[ℂ] ℂ
  project : ι → ℂ → V →ₗ[ℂ] ℂ
  analytic_tangent : ∀ {i z}, z ∈ A.U i → AnalyticAt ℂ (tangent i) z
  analytic_lift : ∀ {i z}, z ∈ A.U i → AnalyticAt ℂ (lift i) z
  analytic_along : ∀ {i z}, z ∈ A.U i →
    ∀ {f : ℂ → V}, AnalyticAt ℂ f z → AnalyticAt ℂ (fun w ↦ along i w (f w)) z
  analytic_project : ∀ {i z}, z ∈ A.U i →
    ∀ {f : ℂ → V}, AnalyticAt ℂ f z → AnalyticAt ℂ (fun w ↦ project i w (f w)) z
  along_tangent : ∀ {i z}, z ∈ A.U i → along i z (tangent i z) = 1
  project_tangent : ∀ {i z}, z ∈ A.U i → project i z (tangent i z) = 0
  project_lift : ∀ {i z}, z ∈ A.U i → project i z (lift i z) = 1
  resolve : ∀ {i z}, z ∈ A.U i → ∀ {v}, project i z v = 0 → along i z v • tangent i z = v
  move_tangent : ∀ {i j z}, z ∈ A.U i → z ∈ A.U j →
    J.move i j z (tangent j z) = tangent i z
  project_move : ∀ {i j z}, z ∈ A.U i → z ∈ A.U j →
    ∀ v, project i z (J.move i j z v) = project j z v
  bound : ℝ
  pos : 1 ≤ bound
  norm_tangent : ∀ {i z}, z ∈ A.U i → ‖tangent i z‖ * weight z ^ 2 ≤ bound
  norm_lift : ∀ {i z}, z ∈ A.U i → ‖lift i z‖ ≤ bound * weight z
  norm_along : ∀ {i z}, z ∈ A.U i → ∀ v, ‖along i z v‖ ≤ bound * weight z ^ 2 * ‖v‖
  norm_project : ∀ {i z}, z ∈ A.U i → ∀ v, ‖project i z v‖ * weight z ≤ bound * ‖v‖

end LinearPatches

end ComplexGeometry.ProjectiveGrowth
