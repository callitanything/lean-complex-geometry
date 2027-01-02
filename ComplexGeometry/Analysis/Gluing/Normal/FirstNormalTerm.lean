module

public import ComplexGeometry.Analysis.Gluing.Charts.LinearDifferences
import ComplexGeometry.Analysis.Gluing.Normal.TangentSplitting

/-!
# A holomorphic first normal term with prescribed quotient

Correct a collection of local right inverses of the normal projection by
a tangent-valued family. The projection of the resulting lift is unchanged.
-/

@[expose] public noncomputable section

open Function Filter Set TauCeti Metric MeasureTheory
open scoped Topology ComplexConjugate ContDiff

namespace ComplexGeometry.ProjectiveGrowth

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {A : Cover ι} {z : ℂ} {i j : ι}

variable {K L M : ℝ} {n : ℕ} {u v : ι → ℂ → V} {c d : ι → ι → ℂ → V}

variable {J : LinearPatches A V} (P : J.NegativeNormal)

namespace LinearPatches.NegativeNormal

/-- The linear terms of the desired local maps. -/
theorem exists_first [Fintype ι] (P : J.NegativeNormal) :
    ∃ (M : ℝ) (u : ι → ℂ → V), 1 ≤ M ∧ A.Bounded 1 M u ∧
      (∀ {i z}, z ∈ A.U i → P.project i z (u i z) = 1) ∧
      ∀ {i j z}, z ∈ A.U i → z ∈ A.U j → u i z = J.move i j z (u j z) := by
  obtain ⟨K,hK,hk⟩ := A.exists_canSplit
  have hu : A.Bounded 1 P.bound P.lift :=
    ⟨P.analytic_lift,fun {_ _} hi ↦ by rw [pow_one]; exact P.norm_lift hi⟩
  have hd := J.bounded_diff hu
  have ht : ∀ {i j z}, z ∈ A.U i → z ∈ A.U j →
      P.project i z (J.diff P.lift i j z) = 0 := by
    intro i j z hi hj
    rw [diff, map_sub, P.project_move hi hj, P.project_lift hi, P.project_lift hj, sub_self]
  have hp := zero_le_one.trans P.pos
  have hj := zero_le_one.trans J.pos
  have hn := zero_le_one.trans hK
  obtain ⟨v,hv,hp',he⟩ := P.tangent_split hk hn (by positivity) hd ht
  let R := K * (P.bound * (P.bound + J.bound * P.bound)) * P.bound
  have hr : 0 ≤ R := by dsimp [R]; positivity
  refine ⟨P.bound + R,P.lift - v,P.pos.trans (le_add_of_nonneg_right hr),
    ⟨?_,?_⟩,?_,?_⟩
  · intro i z hi
    exact (hu.analytic hi).sub (hv.analytic hi)
  · intro i z hi
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hu.norm hi) (hv.norm hi))
  · intro i z hi
    simp only [Pi.sub_apply, map_sub, P.project_lift hi, hp' hi, sub_zero]
  · intro i j z hi hj
    apply sub_eq_zero.mp
    change J.diff (P.lift - v) i j z = 0
    rw [diff_sub, he hi hj,sub_self]

end LinearPatches.NegativeNormal

end ComplexGeometry.ProjectiveGrowth
