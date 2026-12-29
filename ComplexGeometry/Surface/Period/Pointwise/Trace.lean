module

public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.TwoForm
public import Mathlib.Analysis.Complex.Basic

/-!
# Invariant two-forms and the trace in complex dimension two
-/

@[expose] public noncomputable section

open ContinuousAlternatingMap Complex
open scoped BigOperators

namespace ComplexGeometry.SurfaceAnalysis
namespace Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {ω : E [⋀^Fin 2]→L[ℝ] ℝ}

set_option maxHeartbeats 460000

def Invariant (ω : E [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∀ u v : E, ω ![I • u, I • v] = ω ![u, v]

def firstSlot (ω : E [⋀^Fin 2]→L[ℝ] ℝ) (v : E) : E →ₗ[ℝ] ℝ where
  toFun u := ω ![u, v]
  map_add' u w := ω.toAlternatingMap.map_vecCons_add ![v] u w
  map_smul' c u := ω.toAlternatingMap.map_vecCons_smul ![v] c u

theorem Invariant.mixed (hw : Invariant ω) (u v : E) :
    ω ![I • u, v] = - ω ![u, I • v] := by
  have h := hw (I • u) v
  rw [smul_smul,I_mul_I,neg_one_smul] at h
  change firstSlot ω (I • v) (-u) = _ at h
  rw [map_neg] at h
  exact h.symm

theorem Invariant.square (hw : Invariant ω) (u v : E) :
    wedgePow ω 2 ![u,I • u,v,I • v] =
      2 * (ω ![u,I • u] * ω ![v,I • v] - (ω ![u,v])^2 - (ω ![u,I • v])^2) := by
  rw [wedgePow_two_apply,hw u v,hw.mixed]
  ring

theorem Invariant.zero_of_trace (hw : Invariant ω)
    {ι : Type*} [Fintype ι] (e : ι → E)
    (he : ∀ l : E →ₗ[ℝ] ℝ, (∀ i, l (e i) = 0) → l = 0)
    (ht : ∑ i, ω ![e i,I • e i] = 0)
    (hn : ∀ u v : E, 0 ≤ wedgePow ω 2 ![u,I • u,v,I • v]) :
    ω = 0 := by
  have hzero (v : E) : firstSlot ω v = 0 := by
    apply he
    let f (i : ι) := ω ![e i,I • e i] * ω ![v,I • v]
    have h (i : ι) : (ω ![e i,v])^2 + (ω ![e i,I • v])^2 ≤ f i := by
      have ha := hn (e i) v
      rw [hw.square] at ha
      unfold f
      linarith
    have hf : ∀ i ∈ Finset.univ, 0 ≤ f i := fun i _ ↦ le_trans
      (add_nonneg (sq_nonneg _) (sq_nonneg _)) (h i)
    have hsum : ∑ i, f i = 0 := by
      unfold f
      rw [← Finset.sum_mul,ht,zero_mul]
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hf).mp hsum i (Finset.mem_univ i)
    change ω ![e i,v] = 0
    nlinarith [h i, sq_nonneg (ω ![e i,I • v])]
  ext p
  have hp : p = ![p 0,p 1] := by funext i; fin_cases i <;> rfl
  rw [hp]
  exact DFunLike.congr_fun (hzero (p 1)) (p 0)

end Pointwise
end ComplexGeometry.SurfaceAnalysis
