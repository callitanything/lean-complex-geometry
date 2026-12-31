module

public import AtiyahSinger.Analysis.SmoothIdempotentCorrection
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Normed.Algebra.Basic

/-!
# Splitting an operator into idempotents

The Lagrange polynomials of the nodes `0, 1, …, r` send an operator to `r` commuting elements. On
the open set where these are nearly idempotent and the corrected idempotents have small products,
the corrected idempotents are orthogonal and depend smoothly on the operator. The operator
`∑ (i + 1) pᵢ` of an orthogonal family lies in this set and gives back the family.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open AtiyahSinger Polynomial
open scoped ContDiff Topology

section Banach
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem eq_zero_of_idempotent_of_norm_lt {e : A} (he : IsIdempotentElem e) (h : ‖e‖ < 1) :
    e = 0 := by
  by_contra h0
  have hp := norm_pos_iff.mpr h0
  have := (congrArg norm he.eq).symm.le.trans (norm_mul_le e e)
  nlinarith

omit [CompleteSpace A] in
theorem commute_idempotentCorrection {a c : A} (h : Commute c a) :
    Commute c (idempotentCorrection a) := by
  have hx : Commute c ((4 : ℝ) • (a * a - a)) := ((h.mul_right h).sub_right h).smul_right _
  refine Commute.smul_right ((Commute.one_right c).add_right (Commute.mul_right
    ((h.smul_right _).sub_right (Commute.one_right c)) ?_)) _
  exact Commute.tsum_right c fun n ↦ (hx.pow_right n).smul_right _

/-- Polynomials that pick one value among `1, …, r`. -/
def nodePoly (r : ℕ) (i : Fin r) : ℝ[X] :=
  Lagrange.basis Finset.univ (fun k : Fin (r + 1) ↦ (k : ℝ)) i.succ

/-- The idempotent near the value of the `i`-th polynomial at `T`. -/
def nodeProj (r : ℕ) (i : Fin r) (T : A) : A := idempotentCorrection (aeval T (nodePoly r i))

variable (A) in
/-- The operators for which the values of the polynomials satisfy the norm condition of the
correction and distinct corrected idempotents have products of norm less than one. -/
def splitDomain (r : ℕ) : Set A :=
  {T | (∀ i, ‖(4 : ℝ) • (aeval T (nodePoly r i) * aeval T (nodePoly r i) -
      aeval T (nodePoly r i))‖ < 1) ∧
    ∀ i j, i ≠ j → ‖nodeProj r i T * nodeProj r j T‖ < 1}

omit [CompleteSpace A] in
theorem contDiff_aeval (p : ℝ[X]) : ContDiff ℝ ∞ (fun T : A ↦ aeval T p) := by
  simp only [aeval_eq_sum_range]
  exact ContDiff.sum fun k _ ↦ (contDiff_id.pow k).const_smul _

theorem contDiffAt_nodeProj {r : ℕ} {T : A} (i : Fin r)
    (h : ‖(4 : ℝ) • (aeval T (nodePoly r i) * aeval T (nodePoly r i) -
      aeval T (nodePoly r i))‖ < 1) : ContDiffAt ℝ ∞ (nodeProj r i) T :=
  (contDiffAt_idempotentCorrection _ h).comp T (contDiff_aeval _).contDiffAt

theorem isOpen_splitDomain (r : ℕ) : IsOpen (splitDomain A r) := by
  refine isOpen_iff_mem_nhds.mpr fun T hT ↦ ?_
  refine Filter.Eventually.and (p := fun T : A ↦ ∀ i, ‖(4 : ℝ) • (aeval T (nodePoly r i) *
    aeval T (nodePoly r i) - aeval T (nodePoly r i))‖ < 1) (q := fun T : A ↦ ∀ i j, i ≠ j →
      ‖nodeProj r i T * nodeProj r j T‖ < 1) ?_ ?_
  · refine Filter.eventually_all.mpr fun i ↦ ?_
    have hc : Continuous fun T : A ↦ ‖(4 : ℝ) • (aeval T (nodePoly r i) * aeval T (nodePoly r i) -
        aeval T (nodePoly r i))‖ := by
      have := (contDiff_aeval (A := A) (nodePoly r i)).continuous
      fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (hT.1 i)
  · refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
      Filter.eventually_all.mpr fun hij ↦ ?_
    exact ((contDiffAt_nodeProj i (hT.1 i)).continuousAt.mul
      (contDiffAt_nodeProj j (hT.1 j)).continuousAt).norm.eventually_lt continuousAt_const
        (hT.2 i j hij)

theorem nodeProj_idempotent {r : ℕ} {T : A} (hT : T ∈ splitDomain A r) (i : Fin r) :
    IsIdempotentElem (nodeProj r i T) := isIdempotentElem_idempotentCorrection _ (hT.1 i)

omit [CompleteSpace A] in
theorem nodeProj_commute {r : ℕ} (T : A) (i j : Fin r) :
    Commute (nodeProj r i T) (nodeProj r j T) :=
  (commute_idempotentCorrection (commute_idempotentCorrection
    (show Commute (aeval T (nodePoly r j)) (aeval T (nodePoly r i)) by
      rw [commute_iff_eq, ← map_mul, ← map_mul, mul_comm])).symm)

theorem nodeProj_orthogonal {r : ℕ} {T : A} (hT : T ∈ splitDomain A r) {i j : Fin r} (h : i ≠ j) :
    nodeProj r i T * nodeProj r j T = 0 :=
  eq_zero_of_idempotent_of_norm_lt ((nodeProj_idempotent hT i).mul_of_commute
    (nodeProj_commute T i j) (nodeProj_idempotent hT j)) (hT.2 i j h)

omit [CompleteSpace A] in
theorem aeval_sum_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → A)
    (hp : ∀ i, IsIdempotentElem (p i)) (ho : ∀ i j, i ≠ j → p i * p j = 0) (c : ι → ℝ)
    (q : ℝ[X]) : aeval (∑ k, c k • p k) q =
      q.eval 0 • (1 - ∑ k, p k) + ∑ k, q.eval (c k) • p k := by
  have hm (i : ι) (d : ι → ℝ) : (∑ k, d k • p k) * p i = d i • p i := by
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · rw [smul_mul_assoc, (hp i).eq]
    · intro b _ hb
      rw [smul_mul_assoc, ho b i hb, smul_zero]
    · simp
  have h1 : (∑ k, p k) = ∑ k, (1 : ℝ) • p k := by simp
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂, eval_add, add_smul, Finset.sum_add_distrib]
    abel
  | monomial n a =>
    induction n with
    | zero => simp [Algebra.algebraMap_eq_smul_one, smul_sub, Finset.smul_sum]
    | succ n ih =>
      have hs : (monomial (n + 1) a : ℝ[X]) = X * monomial n a := by
        rw [X_mul_monomial]
      have hz : (∑ k, c k • p k) * (1 - ∑ k, p k) = 0 := by
        rw [mul_sub, mul_one, Finset.mul_sum]
        simp [hm]
      rw [hs, map_mul, aeval_X, ih, mul_add, mul_smul_comm, hz, smul_zero, zero_add,
        Finset.mul_sum]
      simp only [mul_smul_comm, hm, eval_mul, eval_X, zero_mul, zero_smul, zero_add, smul_smul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]

omit [CompleteSpace A] in
/-- At a sum of orthogonal projections with weights `1, …, r` the polynomial gives them back. -/
theorem aeval_nodePoly_flag {r : ℕ} (p : Fin r → A) (hp : ∀ i, IsIdempotentElem (p i))
    (ho : ∀ i j, i ≠ j → p i * p j = 0) (i : Fin r) :
    aeval (∑ k : Fin r, (((k : ℕ) : ℝ) + 1) • p k) (nodePoly r i) = p i := by
  classical
  have hv : Set.InjOn (fun k : Fin (r + 1) ↦ (k : ℝ)) (Finset.univ : Finset (Fin (r + 1))) :=
    fun a _ b _ h ↦ Fin.ext (Nat.cast_injective h)
  have h0 : (nodePoly r i).eval 0 = 0 := by
    have := Lagrange.eval_basis_of_ne (v := fun k : Fin (r + 1) ↦ (k : ℝ)) (s := Finset.univ)
      (i := i.succ) (j := 0) (Fin.succ_ne_zero i) (Finset.mem_univ _)
    simpa [nodePoly] using this
  have hk (k : Fin r) : (nodePoly r i).eval (((k : ℕ) : ℝ) + 1) = if k = i then 1 else 0 := by
    have hc : ((k : ℕ) : ℝ) + 1 = ((k.succ : Fin (r + 1)) : ℝ) := by simp
    rw [hc, nodePoly]
    split_ifs with h
    · subst h
      exact Lagrange.eval_basis_self hv (Finset.mem_univ _)
    · exact Lagrange.eval_basis_of_ne (v := fun k : Fin (r + 1) ↦ (k : ℝ))
        (fun h' ↦ h (Fin.succ_injective _ h').symm) (Finset.mem_univ _)
  rw [aeval_sum_orthogonal p hp ho, h0, zero_smul, zero_add]
  simp [hk]

omit [CompleteSpace A] in
theorem flag_mem_splitDomain {r : ℕ} (p : Fin r → A) (hp : ∀ i, IsIdempotentElem (p i))
    (ho : ∀ i j, i ≠ j → p i * p j = 0) :
    (∑ k : Fin r, (((k : ℕ) : ℝ) + 1) • p k) ∈ splitDomain A r ∧
      ∀ i, nodeProj r i (∑ k : Fin r, (((k : ℕ) : ℝ) + 1) • p k) = p i := by
  have h (i : Fin r) : nodeProj r i (∑ k : Fin r, (((k : ℕ) : ℝ) + 1) • p k) = p i := by
    rw [nodeProj, aeval_nodePoly_flag p hp ho, idempotentCorrection_eq _ (hp i)]
  refine ⟨⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, h⟩
  · rw [aeval_nodePoly_flag p hp ho, (hp i).eq, sub_self, smul_zero, norm_zero]
    exact one_pos
  · rw [h, h, ho i j hij, norm_zero]
    exact one_pos

end Banach
end IndexInterop.ChernWeil
