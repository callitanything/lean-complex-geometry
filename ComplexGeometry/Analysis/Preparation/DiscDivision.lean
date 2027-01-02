module

import ComplexGeometry.Analysis.Preparation.CauchyDivision
public import ComplexGeometry.Analysis.Preparation.DiscPreparation
public import ComplexGeometry.Analysis.Preparation.CauchyRemainder
import ComplexGeometry.Analysis.Preparation.PolynomialOrder

/-!
# Division on a disc with no boundary zeros

The same formulas apply on the whole open disc, even when the zeros
of the divisor split into several clusters.
-/

@[expose] public noncomputable section

open Filter Metric Polynomial Set
open scoped Topology

namespace ComplexGeometry

/-- Only the values of this quotient on the boundary will be integrated. -/
def discWeightQuotient (f g : ℂ → ℂ) (c : ℂ) (r : ℝ) (w : ℂ) : ℂ :=
  g w / (discPolynomial f c r).eval w

def discQuotient (f g : ℂ → ℂ) (c : ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  discCauchy (discWeightQuotient f g c r) c r z / discUnit f c r z

def discRemainder (f g : ℂ → ℂ) (c : ℂ) (r : ℝ) (d : ℕ) : ℂ[X] :=
  cauchyRemainder (discPolynomial f c r) d (discWeightQuotient f g c r) c r

namespace IsWeierstrassDisc

variable {f g : ℂ → ℂ} {c : ℂ} {r : ℝ} (h : IsWeierstrassDisc f c r)

theorem discDivision {z : ℂ} (hg : AnalyticOnNhd ℂ g (closedBall c r))
    (hz : z ∈ ball c r) :
    g z = discQuotient f g c r z * f z + (discRemainder f g c r h.degree).eval z := by
  have hn (w) (hw : w ∈ sphere c r) : (discPolynomial f c r).eval w ≠ 0 := by
    rw [h.discPolynomial_eq]
    exact h.eval_polynomial_boundary w hw
  have ha : ContinuousOn (discWeightQuotient f g c r) (sphere c r) :=
    (hg.continuousOn.mono sphere_subset_closedBall).div
      (fun w _ ↦ (analyticAt_polynomial_eval _ w).continuousAt.continuousWithinAt) hn
  have hd : (discPolynomial f c r).natDegree ≤ h.degree := by
    rw [h.discPolynomial_eq, h.natDegree_polynomial]
  have he (w) (hw : w ∈ sphere c r) :
      g w = (discPolynomial f c r).eval w * discWeightQuotient f g c r w :=
    (mul_div_cancel₀ _ (hn w hw)).symm
  obtain ⟨hu,hf⟩ := h.discUnit_spec hz
  rw [discCauchy_division hg ha hd he hz, discQuotient, discRemainder, hf,
    ← mul_assoc, div_mul_cancel₀ _ hu]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F G : E × ℂ → ℂ} {a : E} (hd : IsWeierstrassDisc (fun z ↦ F (a,z)) c r)
  (ha : ∀ z ∈ closedBall c r, AnalyticAt ℂ F (a,z))
  (hb : ∀ z ∈ sphere c r, AnalyticAt ℂ G (a,z))

include hd ha hb

theorem analyticAt_discWeightQuotient (w : ℂ) (hw : w ∈ sphere c r) :
    AnalyticAt ℂ (fun p : E × ℂ ↦ discWeightQuotient (fun z ↦ F (p.1,z))
      (fun z ↦ G (p.1,z)) c r p.2) (a,w) := by
  apply (hb w hw).fun_div (hd.analyticAt_discPolynomial_eval ha w)
  rw [hd.discPolynomial_eq]
  exact hd.eval_polynomial_boundary w hw

theorem analyticAt_discQuotient {z : ℂ} (hz : z ∈ ball c r) :
    AnalyticAt ℂ (fun p : E × ℂ ↦ discQuotient (fun w ↦ F (p.1,w))
      (fun w ↦ G (p.1,w)) c r p.2) (a,z) :=
  (analyticAt_discCauchy (hd.analyticAt_discWeightQuotient ha hb) hz).div
    (hd.analyticAt_discUnit ha hz) (hd.discUnit_spec hz).1

theorem isWeierstrassRemainderAt_discRemainder :
    IsWeierstrassRemainderAt
      (fun x ↦ discRemainder (fun w ↦ F (x,w)) (fun w ↦ G (x,w)) c r hd.degree) a hd.degree := by
  unfold discRemainder
  exact isWeierstrassRemainderAt_cauchyRemainder
    (P := fun x ↦ discPolynomial (fun w ↦ F (x,w)) c r)
    (A := fun p ↦ discWeightQuotient (fun w ↦ F (p.1,w)) (fun w ↦ G (p.1,w)) c r p.2)
    hd.degree hd.pos (hd.analyticAt_discWeightQuotient ha hb)
    (hd.analyticAt_coeff_discPolynomial ha)

end IsWeierstrassDisc

end ComplexGeometry
