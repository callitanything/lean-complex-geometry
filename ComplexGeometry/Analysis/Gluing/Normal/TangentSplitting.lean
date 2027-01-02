module

public import ComplexGeometry.Analysis.Gluing.Charts.LinearDifferences
public import ComplexGeometry.Analysis.Cousin.Patching
import ComplexGeometry.Analysis.Cousin.Growth

/-!
# Splitting the tangent part of an additive cocycle
-/

@[expose] public noncomputable section

open Function Filter Set TauCeti Metric MeasureTheory
open scoped Topology ComplexConjugate ContDiff

namespace ComplexGeometry.ProjectiveGrowth

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {A : Cover ι} {z : ℂ} {i j : ι}

variable {K L M : ℝ} {n : ℕ} {u v : ι → ℂ → V} {c d : ι → ι → ℂ → V}

variable {J : LinearPatches A V} (P : J.NegativeNormal)

/-- The uniform scalar estimate, used once for each of the two lines. -/
def Cover.CanSplit (A : Cover ι) (C : ℝ) : Prop :=
  ∀ {n : ℕ} {M : ℝ} {c : ι → ι → ℂ → ℂ}, 0 ≤ M →
    A.IsCocycle c →
    (∀ i j z, z ∈ A.U i → z ∈ A.U j → ‖c i j z‖ ≤ M * weight z ^ n) →
    ∃ b : ι → ℂ → ℂ, A.Bounded n (C * M) b ∧
      ∀ i j z, z ∈ A.U i → z ∈ A.U j → b i z - b j z = c i j z

theorem Cover.exists_canSplit (A : Cover ι) [Fintype ι] : ∃ C, 1 ≤ C ∧ A.CanSplit C := by
  obtain ⟨C,hC,h⟩ := A.exists_splitting_bound
  refine ⟨C,hC,?_⟩
  intro n M c hM hc hm
  obtain ⟨b,hb,he,hb'⟩ := h n M c hM hc hm
  exact ⟨b,⟨fun {_ _} hi ↦ hb _ _ hi,fun {_ _} hi ↦ hb' _ _ hi⟩,he⟩

namespace LinearPatches.NegativeNormal

theorem along_move (hi : z ∈ A.U i) (hj : z ∈ A.U j)
    {w : V} (hw : P.project j z w = 0) :
    P.along i z (J.move i j z w) = P.along j z w := by
  conv_lhs => rw [← P.resolve hj hw, map_smul, P.move_tangent hi hj, map_smul,
    P.along_tangent hi, smul_eq_mul, mul_one]

theorem tangent_split (hK : A.CanSplit K) (hk : 0 ≤ K) (hM : 0 ≤ M)
    (hc : J.BoundedCocycle n M c)
    (ht : ∀ {i j z}, z ∈ A.U i → z ∈ A.U j → P.project i z (c i j z) = 0) :
    ∃ v, A.Bounded n (K * (P.bound * M) * P.bound) v ∧
      (∀ {i z}, z ∈ A.U i → P.project i z (v i z) = 0) ∧
      ∀ {i j z}, z ∈ A.U i → z ∈ A.U j → J.diff v i j z = c i j z := by
  let t (i j : ι) (z : ℂ) := P.along i z (c i j z)
  have hp := zero_le_one.trans P.pos
  have ht' : A.IsCocycle t := by
    constructor
    · exact fun _ _ _ hi hj ↦ P.analytic_along hi (hc.analytic hi hj)
    · intro i j k z hi hj hk
      unfold t
      rw [← hc.add hi hj hk, map_add, P.along_move hi hj (ht hj hk)]
  have hm : ∀ i j z, z ∈ A.U i → z ∈ A.U j →
      ‖t i j z‖ ≤ P.bound * M * weight z ^ (n + 2) := by
    intro i j z hi hj
    refine (P.norm_along hi (c i j z)).trans ?_
    calc
      _ ≤ P.bound * weight z ^ 2 * (M * weight z ^ n) :=
        mul_le_mul_of_nonneg_left (hc.norm hi hj) (by positivity)
      _ = _ := by rw [pow_add]; ring
  obtain ⟨b,hb,he⟩ := hK (mul_nonneg hp hM) ht' hm
  refine ⟨fun i z ↦ b i z • P.tangent i z,⟨?_,?_⟩,?_,?_⟩
  · intro i z hi
    exact (hb.analytic hi).smul (P.analytic_tangent hi)
  · intro i z hi
    rw [norm_smul]
    have hw := weight_pos z
    calc
      _ ≤ (K * (P.bound * M) * weight z ^ (n + 2)) * ‖P.tangent i z‖ :=
        mul_le_mul_of_nonneg_right (hb.norm hi) (norm_nonneg _)
      _ = K * (P.bound * M) * weight z ^ n * (‖P.tangent i z‖ * weight z ^ 2) := by
        rw [pow_add]; ring
      _ ≤ K * (P.bound * M) * weight z ^ n * P.bound :=
        mul_le_mul_of_nonneg_left (P.norm_tangent hi) (by positivity)
      _ = _ := by ring
  · intro i z hi
    rw [map_smul,P.project_tangent hi,smul_zero]
  · intro i j z hi hj
    rw [diff, map_smul, P.move_tangent hi hj, ← sub_smul, he i j z hi hj]
    exact P.resolve hi (ht hi hj)

end LinearPatches.NegativeNormal

end ComplexGeometry.ProjectiveGrowth
