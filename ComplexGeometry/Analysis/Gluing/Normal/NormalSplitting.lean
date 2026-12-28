module

public import ComplexGeometry.Analysis.Gluing.Normal.TangentSplitting

/-!
# An additive splitting with a bound uniform in the positive order

The normal quotient lowers the order by one. After lifting the scalar
solution, the residual cocycle takes values in the tangent line.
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

theorem normal_lift (hK : A.CanSplit K) (hk : 0 ≤ K) (hM : 0 ≤ M)
    (hc : J.BoundedCocycle (n+1) M c) :
    ∃ u, A.Bounded (n+1) (K * (P.bound * M) * P.bound) u ∧
      ∀ {i j z}, z ∈ A.U i → z ∈ A.U j → P.project i z ((c - J.diff u) i j z) = 0 := by
  let t (i j : ι) (z : ℂ) := P.project i z (c i j z)
  have hp := zero_le_one.trans P.pos
  have ht : A.IsCocycle t := by
    constructor
    · exact fun _ _ _ hi hj ↦ P.analytic_project hi (hc.analytic hi hj)
    · intro i j k z hi hj hk
      unfold t
      rw [← hc.add hi hj hk, map_add, P.project_move hi hj]
  have hm : ∀ i j z, z ∈ A.U i → z ∈ A.U j →
      ‖t i j z‖ ≤ P.bound * M * weight z ^ n := by
    intro i j z hi hj
    apply le_of_mul_le_mul_right _ (weight_pos z)
    refine (P.norm_project hi (c i j z)).trans ?_
    rw [show P.bound * M * weight z ^ n * weight z =
      P.bound * (M * weight z ^ (n+1)) by rw [pow_succ]; ring]
    exact mul_le_mul_of_nonneg_left (hc.norm hi hj) hp
  obtain ⟨b,hb,he⟩ := hK (mul_nonneg hp hM) ht hm
  refine ⟨fun i z ↦ b i z • P.lift i z,⟨?_,?_⟩,?_⟩
  · intro i z hi
    exact (hb.analytic hi).smul (P.analytic_lift hi)
  · intro i z hi
    have hw := weight_pos z
    rw [norm_smul]
    refine (mul_le_mul (hb.norm hi) (P.norm_lift hi) (norm_nonneg _) (by positivity)).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)
  · intro i j z hi hj
    simp only [Pi.sub_apply,diff,map_sub,P.project_move hi hj,map_smul,
      P.project_lift hi,P.project_lift hj,smul_eq_mul,mul_one,he i j z hi hj,t,sub_self]

/-- Uniform right inverse bound for differences in each positive degree. -/
theorem exists_bound [Fintype ι] (P : J.NegativeNormal) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ} {M : ℝ} {c : ι → ι → ℂ → V}, 0 ≤ M →
      J.BoundedCocycle (n+1) M c → ∃ u, A.Bounded (n+1) (C * M) u ∧
        ∀ {i j z}, z ∈ A.U i → z ∈ A.U j → J.diff u i j z = c i j z := by
  obtain ⟨K,hk,hK⟩ := A.exists_canSplit
  let B := K * P.bound * P.bound
  let C := B + B * (1 + (B + J.bound * B))
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro n M c hM hc
  have hk' := zero_le_one.trans hk
  have hp := zero_le_one.trans P.pos
  have hj := zero_le_one.trans J.pos
  have hb : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨u,hu,ht⟩ := P.normal_lift hK hk' hM hc
  have hd := hc.sub (J.bounded_diff hu)
  obtain ⟨v,hv,_,he⟩ := P.tangent_split hK hk' (by positivity) hd ht
  have hh := hu.add hv
  refine ⟨u + v,⟨hh.analytic,?_⟩,?_⟩
  · intro i z hi
    refine (hh.norm hi).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (weight_pos z).le _))
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 C) hM)
    exact le_of_eq (by dsimp [C,B]; ring)
  · intro i j z hi hj
    rw [diff_add,he hi hj]
    exact add_sub_cancel _ _

end LinearPatches.NegativeNormal

end ComplexGeometry.ProjectiveGrowth
