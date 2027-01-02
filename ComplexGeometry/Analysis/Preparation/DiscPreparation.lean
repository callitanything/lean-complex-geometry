module

import ComplexGeometry.Analysis.Preparation.AnalyticCoefficients
public import ComplexGeometry.Analysis.Preparation.DiscCauchy
public import ComplexGeometry.Analysis.Disc.Trace.DiscNewton
import ComplexGeometry.Analysis.Preparation.PolynomialOrder
import ComplexGeometry.Analysis.Removable.RemovableQuotient
import ComplexGeometry.Analysis.Disc.Root.DiscStability

/-!
# A nonvanishing analytic factor on a Weierstrass disc
-/

@[expose] public noncomputable section

open Filter Metric Polynomial Set
open scoped Topology

namespace ComplexGeometry

/-- Divide only on the circle, where the polynomial has no zeros. -/
def discUnit (f : ℂ → ℂ) (c : ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  discCauchy (fun w ↦ f w / (discPolynomial f c r).eval w) c r z

namespace IsWeierstrassDisc

variable {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (h : IsWeierstrassDisc f c r)

include h in
theorem discUnit_spec {z : ℂ} (hz : z ∈ ball c r) :
    discUnit f c r z ≠ 0 ∧ f z = discUnit f c r z * (discPolynomial f c r).eval z := by
  let g := fun w ↦ h.polynomial.eval w
  let u := regularizedQuotient f g
  have hg (w) : AnalyticAt ℂ g w := analyticAt_polynomial_eval _ _
  have hn (w) (hw : w ∈ closedBall c r) : analyticOrderAt g w ≠ ⊤ :=
    (h.order_polynomial hw).trans_ne (h.order_ne_top hw)
  have hu (w) (hw : w ∈ closedBall c r) : AnalyticAt ℂ u w ∧ f w = u w * g w := by
    obtain ⟨ha,he⟩ := analyticAt_regularizedQuotient (h.analytic w hw) (hg w) (hn w hw)
      (h.order_polynomial hw).le
    exact ⟨ha,he.eq_of_nhds⟩
  have he : EqOn (fun w ↦ f w / h.polynomial.eval w) u (sphere c r) :=
    fun w hw ↦ (div_eq_iff (h.eval_polynomial_boundary w hw)).mpr
      (hu w (sphere_subset_closedBall hw)).2
  rw [discUnit, h.discPolynomial_eq, discCauchy_congr h.pos.le he,
    discCauchy_eq (fun w hw ↦ (hu w hw).1) hz]
  have hzc := ball_subset_closedBall hz
  exact ⟨regularizedQuotient_ne_zero (h.analytic z hzc) (hg z) (hn z hzc) (h.order_polynomial hzc),
    (hu z hzc).2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F : E × ℂ → ℂ} {a : E} (hd : IsWeierstrassDisc (fun z ↦ F (a, z)) c r)
  (ha : ∀ z ∈ closedBall c r, AnalyticAt ℂ F (a, z))

include hd ha

theorem eventually_monic_discPolynomial :
    ∀ᶠ x in 𝓝 a, (discPolynomial (fun z ↦ F (x,z)) c r).Monic ∧
      (discPolynomial (fun z ↦ F (x,z)) c r).natDegree = hd.degree := by
  filter_upwards [hd.eventually_degree_eq ha] with x hx
  obtain ⟨h, he⟩ := hx
  rw [h.discPolynomial_eq]
  exact ⟨h.monic_polynomial, h.natDegree_polynomial.trans he⟩

theorem analyticAt_discPolynomial_eval (z : ℂ) :
    AnalyticAt ℂ (fun p : E × ℂ ↦ (discPolynomial (fun w ↦ F (p.1,w)) c r).eval p.2) (a,z) :=
  AnalyticCoefficientsAt.analyticAt_eval (P := fun x ↦ discPolynomial (fun w ↦ F (x,w)) c r)
    (hd.analyticAt_coeff_discPolynomial ha)
    ((hd.eventually_monic_discPolynomial ha).mono fun _ h ↦ h.2.le) z

theorem analyticAt_discUnit {z : ℂ} (hz : z ∈ ball c r) :
    AnalyticAt ℂ (fun p : E × ℂ ↦ discUnit (fun w ↦ F (p.1,w)) c r p.2) (a,z) := by
  apply analyticAt_discCauchy (F := fun p ↦
    F p / (discPolynomial (fun w ↦ F (p.1,w)) c r).eval p.2) _ hz
  intro w hw
  apply (ha w (sphere_subset_closedBall hw)).fun_div (hd.analyticAt_discPolynomial_eval ha w)
  rw [hd.discPolynomial_eq]
  exact hd.eval_polynomial_boundary w hw

end IsWeierstrassDisc

end ComplexGeometry
