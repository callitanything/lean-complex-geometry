module

public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Compact subsets of punctured vector space
-/

public section

open Function Set Module Metric Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

theorem noncompactSpace_punctured (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : NoncompactSpace {x : E // x ≠ 0} := by
  constructor
  intro h
  have hc := (h.image (continuous_subtypeVal (p := fun x : E ↦ x ≠ 0))).isClosed
  have he : Subtype.val '' (univ : Set {x : E // x ≠ 0}) = ({0}ᶜ : Set E) := by
    ext x
    simp
  rw [he] at hc
  have hh := hc.closure_subset (dense_compl_singleton (0 : E) 0)
  exact hh rfl

variable [ProperSpace E]

omit [NormedSpace ℝ E] [Nontrivial E] in
theorem isCompact_punctured_sphere :
    IsCompact {x : {x : E // x ≠ 0} | ‖x.val‖ = 1} := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  convert isCompact_sphere (0 : E) 1 using 1
  ext x
  simp only [mem_image, mem_ofPred_eq, mem_sphere, dist_zero_right]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hx
    exact ⟨⟨x, by intro h; simp [h] at hx⟩, hx, rfl⟩

omit [NormedSpace ℝ E] [Nontrivial E] in
theorem isCompact_punctured_shell (A : E ≃ₜ E) (h : A 0 = 0) :
    IsCompact {x : {x : E // x ≠ 0} | ‖x.val‖ ≤ 1 ∧ 1 ≤ ‖A.symm x.val‖} := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  convert (isCompact_closedBall (0 : E) 1).inter_right
    (isClosed_le continuous_const A.symm.continuous.norm (f := fun _ ↦ (1 : ℝ))) using 1
  ext x
  simp only [mem_image, mem_ofPred_eq, mem_inter_iff, mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hx
    have he : A.symm 0 = 0 := A.symm_apply_eq.mpr h.symm
    exact ⟨⟨x, by intro e; simp [e, he] at hx; exact zero_lt_one.not_ge hx⟩, hx, rfl⟩

end ComplexGeometry
