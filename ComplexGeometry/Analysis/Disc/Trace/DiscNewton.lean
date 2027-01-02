module

public import ComplexGeometry.Analysis.Disc.Trace.DiscPolynomial
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import ComplexGeometry.Analysis.Disc.Root.DiscStability

/-!
# Analytic elementary symmetric functions of the roots in a disc

Newton's identities express these functions in terms of contour integrals.
The index type for the roots may change from one slice to the next.
-/

@[expose] public noncomputable section

open Filter Metric Set Polynomial
open scoped Topology Classical

namespace ComplexGeometry

def discPolynomial (f : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℂ[X] :=
  if h : IsWeierstrassDisc f c r then h.polynomial else 1

private def elementary (f : ℂ → ℂ) (c : ℂ) (r : ℝ) (k : ℕ) : ℂ :=
  if h : IsWeierstrassDisc f c r then h.rootMultiset.esymm k else 0

namespace IsWeierstrassDisc

variable {c : ℂ} {r : ℝ} {f : ℂ → ℂ} (h : IsWeierstrassDisc f c r)

theorem discPolynomial_eq : discPolynomial f c r = h.polynomial := dite_eq_left h

include h in
private theorem newton (k : ℕ) :
    (k : ℂ) * elementary f c r k = (-1) ^ (k + 1) *
      ∑ a ∈ Finset.antidiagonal k with a.1 < k,
        (-1) ^ a.1 * elementary f c r a.1 * discTrace f (fun z ↦ z ^ a.2) c r := by
  have he := congrArg (MvPolynomial.aeval h.root)
    (MvPolynomial.mul_esymm_eq_sum h.RootIndex ℂ k)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum,
    MvPolynomial.aeval_X] at he
  simp only [elementary, dite_eq_left h, h.trace_pow, rootMultiset]
  exact he

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F : E × ℂ → ℂ} {a : E} (hd : IsWeierstrassDisc (fun z ↦ F (a, z)) c r)
  (ha : ∀ z ∈ closedBall c r, AnalyticAt ℂ F (a, z))

include hd ha

private theorem analyticAt_elementary (k : ℕ) :
    AnalyticAt ℂ (fun x ↦ elementary (fun z ↦ F (x,z)) c r k) a := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k = 0
    · subst k
      apply (analyticAt_const (v := (1 : ℂ))).congr
      filter_upwards [hd.eventually (fun _ ↦ rfl) ha] with x hx
      simp [elementary, hx]
    have ht (m : ℕ) := analyticAt_discTrace (F := F) (G := fun p ↦ p.2 ^ m) (a := a)
      (c := c) hd.pos (fun z hz ↦ ha z (sphere_subset_closedBall hz)) hd.boundary
      (fun _ _ ↦ analyticAt_snd.pow m)
    have hs : AnalyticAt ℂ (fun x ↦ ∑ p ∈ Finset.antidiagonal k with p.1 < k,
        (-1 : ℂ) ^ p.1 * elementary (fun z ↦ F (x,z)) c r p.1 *
          discTrace (fun z ↦ F (x,z)) (fun z ↦ z ^ p.2) c r) a := by
      apply Finset.analyticAt_fun_sum
      exact fun i hi ↦ (analyticAt_const.mul (ih _ (Finset.mem_filter.mp hi).2)).mul (ht i.2)
    have hj : AnalyticAt ℂ (fun x ↦ (k : ℂ) * elementary (fun z ↦ F (x,z)) c r k) a := by
      apply (analyticAt_const (v := (-1 : ℂ) ^ (k + 1)) |>.mul hs).congr
      filter_upwards [hd.eventually (fun _ ↦ rfl) ha] with x hx
      exact (hx.newton k).symm
    have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    simpa [Pi.div_def, mul_div_cancel_left₀ _ hk'] using hj.div analyticAt_const hk'

/-- The coefficients vary analytically even if the number of distinct roots
is not locally constant. -/
theorem analyticAt_coeff_discPolynomial (k : ℕ) :
    AnalyticAt ℂ (fun x ↦ (discPolynomial (fun z ↦ F (x,z)) c r).coeff k) a := by
  by_cases hk : k ≤ hd.degree
  · apply ((analyticAt_const (v := (-1 : ℂ) ^ (hd.degree - k))).mul
      (hd.analyticAt_elementary ha (hd.degree - k))).congr
    filter_upwards [hd.eventually_degree_eq ha] with x hx
    obtain ⟨h,he⟩ := hx
    simp only [Pi.mul_apply, h.discPolynomial_eq, h.coeff_polynomial (he.symm ▸ hk),
      elementary, dite_eq_left h, he]
  · apply (analyticAt_const (v := (0 : ℂ))).congr
    filter_upwards [hd.eventually_degree_eq ha] with x hx
    obtain ⟨h,he⟩ := hx
    rw [h.discPolynomial_eq, coeff_eq_zero_of_natDegree_lt]
    rwa [h.natDegree_polynomial, he, ← not_le]

end IsWeierstrassDisc

end ComplexGeometry
