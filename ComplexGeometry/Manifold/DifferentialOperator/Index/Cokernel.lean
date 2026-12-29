module

public import Mathlib.Algebra.Module.LinearMap.Index
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Solving a pair of equations modulo a one-dimensional cokernel
-/

@[expose] public noncomputable section

open Module Submodule
namespace ComplexGeometry.SurfaceAnalysis
namespace Scalar

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {P : V →ₗ[ℝ] W}

theorem coker_eq_one (hi : P.index = 0)
    {e : V} (he : e ≠ 0) (hz : P e = 0) (h : ∀ x, P x = 0 → ∃ c : ℝ, c • e = x) :
    finrank ℝ (W ⧸ LinearMap.range P) = 1 := by
  let w : LinearMap.ker P := ⟨e,hz⟩
  have hw : w ≠ 0 := fun hh ↦ he (congrArg Subtype.val hh)
  have h₁ : finrank ℝ (LinearMap.ker P) = 1 := by
    refine (finrank_eq_one_iff_of_ne_zero' w hw).2 fun x ↦ ?_
    obtain ⟨c,hc⟩ := h x.1 x.2
    exact ⟨c,Subtype.ext hc⟩
  rw [LinearMap.index_eq_finrank_sub] at hi
  rw [h₁] at hi
  omega

theorem solve_mod (h : finrank ℝ (W ⧸ LinearMap.range P) = 1) {t : W}
    (ht : t ∉ LinearMap.range P) (s : W) :
    ∃ c : ℝ, ∃ u : V, P u = s - c • t := by
  let Q := LinearMap.range P
  have hne : Q.mkQ t ≠ 0 := fun h ↦ ht ((Submodule.Quotient.mk_eq_zero Q).mp h)
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).1 h (Q.mkQ s)
  use c
  change s - c • t ∈ Q
  rw [← Submodule.Quotient.mk_eq_zero Q]
  change Q.mkQ (s - c • t) = 0
  rw [map_sub,map_smul,hc,sub_self]

theorem solve_pair (h : finrank ℝ (W ⧸ LinearMap.range P) = 1) (s t : W) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∃ u : V, P u = a • s + b • t := by
  by_cases ht : t ∈ LinearMap.range P
  · obtain ⟨u,hu⟩ := ht
    exact ⟨0,1,Or.inr one_ne_zero,u,by simpa using hu⟩
  obtain ⟨c,u,hu⟩ := solve_mod h ht s
  exact ⟨1,-c,Or.inl one_ne_zero,u,by rw [one_smul,neg_smul,← sub_eq_add_neg,hu]⟩

end Scalar
end ComplexGeometry.SurfaceAnalysis
