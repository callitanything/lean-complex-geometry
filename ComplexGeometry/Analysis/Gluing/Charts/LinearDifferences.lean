module

public import ComplexGeometry.Analysis.Gluing.Normal.LinearPatches

/-!
# Bounds on local sections and their differences
-/

@[expose] public noncomputable section

open Function Filter Set TauCeti Metric MeasureTheory
open scoped Topology ComplexConjugate ContDiff

namespace ComplexGeometry.ProjectiveGrowth

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {A : Cover ι} {z : ℂ} {i j : ι}

variable {K L M : ℝ} {n : ℕ} {u v : ι → ℂ → V} {c d : ι → ι → ℂ → V}

/-- A local family of holomorphic maps of growth at most the given power. -/
structure Cover.Bounded (A : Cover ι) (n : ℕ) (M : ℝ) (u : ι → ℂ → V) : Prop where
  analytic : ∀ {i z}, z ∈ A.U i → AnalyticAt ℂ (u i) z
  norm : ∀ {i z}, z ∈ A.U i → ‖u i z‖ ≤ M * weight z ^ n

theorem Cover.Bounded.add (hu : A.Bounded n K u) (hv : A.Bounded n L v) :
    A.Bounded n (K + L) (u + v) where
  analytic hi := (hu.analytic hi).add (hv.analytic hi)
  norm hi := by
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hu.norm hi) (hv.norm hi))

namespace LinearPatches

structure BoundedCocycle (J : LinearPatches A V) (n : ℕ) (M : ℝ) (c : ι → ι → ℂ → V) : Prop
    extends J.IsCocycle c where
  norm : ∀ {i j z}, z ∈ A.U i → z ∈ A.U j → ‖c i j z‖ ≤ M * weight z ^ n

variable (J : LinearPatches A V)

def diff (u : ι → ℂ → V) (i j : ι) (z : ℂ) : V := u i z - J.move i j z (u j z)

theorem diff_add (u v : ι → ℂ → V) (i j : ι) (z : ℂ) :
    J.diff (u + v) i j z = J.diff u i j z + J.diff v i j z := by
  simp only [diff, Pi.add_apply, map_add]
  abel

theorem diff_sub (u v : ι → ℂ → V) (i j : ι) (z : ℂ) :
    J.diff (u - v) i j z = J.diff u i j z - J.diff v i j z := by
  simp only [diff, Pi.sub_apply, map_sub]
  abel

theorem bounded_diff (hu : A.Bounded n M u) :
    J.BoundedCocycle n (M + J.bound * M) (J.diff u) where
  analytic hi hj := (hu.analytic hi).sub (J.analytic hi hj (hu.analytic hj))
  add hi hj hk := by
    simp only [diff, map_sub, J.chain hi hj hk]
    abel
  norm hi hj := by
    rw [add_mul, mul_assoc J.bound]
    exact (norm_sub_le _ _).trans (add_le_add (hu.norm hi)
      ((J.norm hi hj _).trans (mul_le_mul_of_nonneg_left (hu.norm hj)
        (zero_le_one.trans J.pos))))

variable {J}

theorem BoundedCocycle.sub (hc : J.BoundedCocycle n K c) (hd : J.BoundedCocycle n L d) :
    J.BoundedCocycle n (K + L) (c - d) where
  analytic hi hj := (hc.analytic hi hj).sub (hd.analytic hi hj)
  add hi hj hk := by
    simp only [Pi.sub_apply, map_sub, ← hc.add hi hj hk, ← hd.add hi hj hk]
    abel
  norm hi hj := by
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hc.norm hi hj) (hd.norm hi hj))

end LinearPatches

end ComplexGeometry.ProjectiveGrowth
