module

public import ComplexGeometry.Analysis.Jet.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-!
# The first homogeneous term and its leading monomial
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Radial

open Filter MvPolynomial
open scoped Topology

variable {ι : Type*} {m : MonomialOrder ι} {a b : ι →₀ ℕ}
  {f g : (ι → ℂ) → ℂ}

/-- A radial leading term. Within the homogeneous term of lowest total degree
we use the **largest** monomial in the order `m`. This formulation also applies
to products before choosing any Taylor expansions for them. -/
def HasInitial (m : MonomialOrder ι) (f : (ι → ℂ) → ℂ) (a : ι →₀ ℕ) : Prop :=
  ∃ P : MvPolynomial ι ℂ, P ≠ 0 ∧ P.IsHomogeneous a.degree ∧ m.degree P = a ∧
    ∀ v : ι → ℂ, Tendsto (fun t : ℂ ↦ f (t • v) / t ^ a.degree) (𝓝[≠] 0) (𝓝 (eval v P))

theorem HasInitial.one (m : MonomialOrder ι) : HasInitial m 1 0 := by
  refine ⟨1, one_ne_zero, ?_, m.degree_one, ?_⟩
  · simpa using isHomogeneous_one ι ℂ
  · intro v
    simp

theorem HasInitial.mul (hf : HasInitial m f a) (hg : HasInitial m g b) :
    HasInitial m (f * g) (a + b) := by
  obtain ⟨P, hp, hp', rfl, hP⟩ := hf
  obtain ⟨Q, hq, hq', rfl, hQ⟩ := hg
  refine ⟨P * Q, mul_ne_zero hp hq, ?_, m.degree_mul hp hq, fun v ↦ ?_⟩
  · rw [map_add]
    exact hp'.mul hq'
  · simpa only [Pi.mul_apply, map_add, pow_add, map_mul, div_mul_div_comm]
      using (hP v).mul (hQ v)

theorem HasInitial.pow (hf : HasInitial m f a) (n : ℕ) :
    HasInitial m (f ^ n) (n • a) := by
  induction n with
  | zero => simpa using HasInitial.one m
  | succ n ih => rw [pow_succ, succ_nsmul]; exact ih.mul hf

theorem hasInitial_prod {I : Type*} {F : I → (ι → ℂ) → ℂ} {A : I → ι →₀ ℕ}
    {s : Finset I} (h : ∀ i ∈ s, HasInitial m (F i) (A i)) :
    HasInitial m (∏ i ∈ s, F i) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasInitial.one m
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj ↦ h j (by simp [hj]))

variable [Fintype ι] {n : ℕ}

theorem eq_pow_mul_dslope (hf : AnalyticAt ℂ f 0) (hz : ∀ k < n, jet f k = 0)
    (v : ι → ℂ) (t : ℂ) :
    t ^ n * (swap dslope (0 : ℂ))^[n] (fun u : ℂ ↦ f (u • v)) t = f (t • v) := by
  simpa only [sub_zero, smul_eq_mul] using
    pow_sub_smul_iterate_dslope_of_zero (f := fun u : ℂ ↦ f (u • v)) (a := 0) n
      (fun k hk ↦ by rw [← eval_jet hf, hz k hk, map_zero]) t

theorem hasInitial_of_jet (m : MonomialOrder ι) (hf : AnalyticAt ℂ f 0)
    (hz : ∀ k < n, jet f k = 0) (hn : jet f n ≠ 0) :
    HasInitial m f (m.degree (jet f n)) := by
  have hd : (m.degree (jet f n)).degree = n := by
    by_contra he
    exact (m.coeff_degree_ne_zero_iff.mpr hn) ((homogeneous_jet hf n).coeff_eq_zero he)
  refine ⟨jet f n, hn, hd.symm ▸ homogeneous_jet hf n, rfl, fun v ↦ ?_⟩
  have ha : AnalyticAt ℂ (fun t : ℂ ↦ f (t • v)) 0 :=
    (show AnalyticAt ℂ f ((0 : ℂ) • v) by simpa using hf).comp (f := fun t : ℂ ↦ t • v)
      (analyticAt_id.fun_smul analyticAt_const)
  rw [hd, eval_jet hf]
  refine ((ha.iterate_dslope 0 n).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (eq_div_iff (pow_ne_zero n (show t ≠ 0 from ht))).mpr
    ((mul_comm _ _).trans (eq_pow_mul_dslope hf hz v t))

end ComplexGeometry.Radial
