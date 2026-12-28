module

public import ComplexGeometry.Algebra.LinearMap.MomentMatrix
public import ComplexGeometry.Analysis.Disc.Trace.ArgumentPrinciple

/-!
# Detecting the number of distinct roots on which an analytic function is nonzero
-/

@[expose] public noncomputable section

open Metric

namespace ComplexGeometry

/-- The determinant of the first `k` rows and columns of the matrix of
contour moments of `g` at the roots of `f`. -/
def discMomentDet (f g : ℂ → ℂ) (c : ℂ) (r : ℝ) (k : ℕ) : ℂ :=
  (Matrix.of fun i j : Fin k ↦
    discTrace f (fun z ↦ g z * z ^ (i.val + j.val)) c r).det

variable {f g : ℂ → ℂ} {c : ℂ} {r : ℝ}

namespace IsWeierstrassDisc

variable (h : IsWeierstrassDisc f c r)

/-- Count *distinct* zeros where the weight is nonzero. -/
def countNonzero (g : ℂ → ℂ) := (h.zeros.filter (fun z ↦ g z ≠ 0)).card

theorem countNonzero_one : h.countNonzero (fun _ ↦ 1) = h.zeros.card := by
  simp [countNonzero]

theorem countNonzero_le_degree (g : ℂ → ℂ) : h.countNonzero g ≤ h.degree :=
  (Finset.card_filter_le _ _).trans h.card_le_degree

include h

private theorem countNonzero_order :
    h.countNonzero g = (h.zeros.filter
      (fun y ↦ (analyticOrderNatAt f y : ℂ) * g y ≠ 0)).card := by
  unfold countNonzero
  congr 1
  exact Finset.filter_congr fun y hy ↦ by
    simp [(h.order_pos hy).ne']

theorem discMomentDet_eq (hg : AnalyticOnNhd ℂ g (closedBall c r)) (k : ℕ) :
    discMomentDet f g c r k =
      (momentMatrix h.zeros (fun y ↦ (analyticOrderNatAt f y : ℂ) * g y) k).det := by
  unfold discMomentDet
  apply congrArg Matrix.det
  ext i j
  simp only [momentMatrix, Matrix.of_apply, mul_assoc]
  exact h.trace_eq_sum (g := fun z ↦ g z * z ^ (i.val + j.val))
    (fun z hz ↦ (hg z hz).mul (analyticAt_id.pow _))

theorem discMomentDet_countNonzero_ne_zero (hg : AnalyticOnNhd ℂ g (closedBall c r)) :
    discMomentDet f g c r (h.countNonzero g) ≠ 0 := by
  rw [h.discMomentDet_eq hg, h.countNonzero_order]
  exact det_momentMatrix_card_ne_zero _ _

theorem le_countNonzero_of_discMomentDet_ne_zero (hg : AnalyticOnNhd ℂ g (closedBall c r))
    {k : ℕ} (hk : discMomentDet f g c r k ≠ 0) : k ≤ h.countNonzero g := by
  rw [h.countNonzero_order]
  rw [h.discMomentDet_eq hg] at hk
  exact le_card_of_det_momentMatrix_ne_zero hk

/-- A finite list of vanishing tests suffices, including for a family
with persistent multiple roots. -/
theorem countNonzero_eq_of_moments {f' g' : ℂ → ℂ} (h' : IsWeierstrassDisc f' c r)
    (hg : AnalyticOnNhd ℂ g (closedBall c r)) (hg' : AnalyticOnNhd ℂ g' (closedBall c r))
    {d : ℕ} (hd : h.degree ≤ d) (hd' : h'.degree ≤ d)
    (he : ∀ k ≤ d, discMomentDet f g c r k = 0 ↔ discMomentDet f' g' c r k = 0) :
    h.countNonzero g = h'.countNonzero g' := by
  apply le_antisymm
  · exact h'.le_countNonzero_of_discMomentDet_ne_zero hg'
      (mt (he _ ((h.countNonzero_le_degree g).trans hd)).mpr
        (h.discMomentDet_countNonzero_ne_zero hg))
  · exact h.le_countNonzero_of_discMomentDet_ne_zero hg
      (mt (he _ ((h'.countNonzero_le_degree g').trans hd')).mp
        (h'.discMomentDet_countNonzero_ne_zero hg'))

end IsWeierstrassDisc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a : E}

theorem analyticAt_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : E → Matrix ι ι ℂ} (h : ∀ i j, AnalyticAt ℂ (fun x ↦ M x i j) a) :
    AnalyticAt ℂ (fun x ↦ (M x).det) a := by
  simp_rw [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun _ _ ↦ analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun _ _ ↦ h _ _)

theorem analyticAt_discMomentDet [FiniteDimensional ℂ E] {F G : E × ℂ → ℂ}
    (hr : 0 < r) (hF : ∀ z ∈ sphere c r, AnalyticAt ℂ F (a, z))
    (hn : ∀ z ∈ sphere c r, F (a, z) ≠ 0)
    (hG : ∀ z ∈ sphere c r, AnalyticAt ℂ G (a, z)) (k : ℕ) :
    AnalyticAt ℂ (fun x ↦ discMomentDet (fun z ↦ F (x, z)) (fun z ↦ G (x, z)) c r k) a := by
  unfold discMomentDet
  apply analyticAt_matrix_det
  exact fun i j ↦ analyticAt_discTrace (G := fun p ↦ G p * p.2 ^ (i.val + j.val)) hr hF hn
    (fun z hz ↦ (hG z hz).mul (analyticAt_snd.pow _))

end ComplexGeometry
