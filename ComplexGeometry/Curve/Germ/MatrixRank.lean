module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import ComplexGeometry.Algebra.LinearMap.PrincipalMinors
public import ComplexGeometry.Manifold.Germ.ScalarPersistence
public import ComplexGeometry.Curve.Germ.Principal
public import ComplexGeometry.Manifold.Germ.ScalarGerm
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import ComplexGeometry.Manifold.Germ.GermCoordinates

/-!
# Local constancy of the rank of a matrix of germs on a complex curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.holomorphicGerms

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {U : Opens B} {x : B} {I J : Type*} [Finite I] [Finite J]
  (A : Matrix I J (HolomorphicFunction ℂ U))

private theorem le_rank_ofOpen_iff (hx : x ∈ U) (n : ℕ) :
    n ≤ (A.map (ofOpen ℂ hx)).rank ↔
      ∃ (r : Fin n → I) (c : Fin n → J), ofOpen ℂ hx (A.submatrix r c).det ≠ 0 := by
  let := isPrincipalIdealRing_curve x
  rw [le_rank_iff_exists_nonzero_minor_of_pid]
  refine exists_congr fun r ↦ exists_congr fun c ↦ ?_
  rw [RingHom.map_det]
  rfl

private theorem eventually_le_rank_ofOpen_iff (hx : x ∈ U) (n : ℕ) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U,
      n ≤ (A.map (ofOpen ℂ hy)).rank ↔ n ≤ (A.map (ofOpen ℂ hx)).rank := by
  have h := eventually_all.mpr fun r : Fin n → I ↦ eventually_all.mpr fun c : Fin n → J ↦
    eventually_ofOpen_eq_zero_iff hx (A.submatrix r c).det
  filter_upwards [h] with y hy
  intro hyU
  rw [le_rank_ofOpen_iff,le_rank_ofOpen_iff]
  exact exists_congr fun r ↦ exists_congr fun c ↦ not_congr (hy r c hyU)

/-- This rank is measured over the local ring, including at points where
the rank after evaluation drops. -/
theorem eventually_rank_ofOpen_eq (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U,
      (A.map (ofOpen ℂ hy)).rank = (A.map (ofOpen ℂ hx)).rank := by
  let n := (A.map (ofOpen ℂ hx)).rank
  filter_upwards [eventually_le_rank_ofOpen_iff A hx n,
    eventually_le_rank_ofOpen_iff A hx (n + 1)] with y h₁ h₂
  exact fun hy ↦ le_antisymm (Nat.le_of_not_gt (fun h ↦
    Nat.lt_irrefl n ((h₂ hy).mp h))) ((h₁ hy).mpr le_rfl)

end ComplexGeometry.holomorphicGerms
