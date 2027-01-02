module

public import ComplexGeometry.Analysis.Hypersurface.Reduced.ReducedEquations
import ComplexGeometry.Analysis.Hypersurface.Reduced.GermProducts

/-!
# Reduced equations for subfamilies of analytic branches

The selected branches need not have distinct weights. The same product
defines their union everywhere the original factorization is reduced.
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open SeveralComplexVariables SeveralComplexVariables.AnalyticGerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {x : E} {f g : E → ℂ}

variable {J : Type*} [Fintype J] {s : J → E → ℂ} {m a : J → ℕ}

omit [FiniteDimensional ℂ E] in
theorem ReducedEquationsAt.zero_iff (h : ReducedEquationsAt f g s m a x) :
    f x = 0 ↔ ∃ i, s i x = 0 := by
  classical
  let p : E → ℂ := fun y ↦ ∏ i, (s i y) ^ m i
  have hp : AnalyticAt ℂ p x := analyticAt_prod_pow h.equations m
  have ha : Associated (ofAnalyticAt p hp) (ofAnalyticAt f h.first) := by
    rw [prod_pow_germ h.equations m hp]
    exact h.factors.first
  obtain ⟨u, hu, hux, he⟩ := (associated_germ_iff hp h.first).mp ha
  have hfx : f x = u x * p x := he.self_of_nhds
  rw [hfx, mul_eq_zero, or_iff_right hux]
  simp only [p, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    by_contra hne
    exact (pow_ne_zero _ hne) hi
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [hi, zero_pow (Nat.ne_of_gt (h.factors.positive i))]⟩

/-- Restricting a product to any subset of the local branches gives
a reduced equation at every point where the factorization is valid. -/
theorem exists_reduced_subproduct (s : J → E → ℂ) (P : J → Prop) :
    ∃ u : E → ℂ, (∀ y, u y = 0 ↔ ∃ i, s i y = 0 ∧ P i) ∧
      ∀ {f g : E → ℂ} {m a : J → ℕ} {y : E}, ReducedEquationsAt f g s m a y →
        ∃ hu : AnalyticAt ℂ u y, Squarefree (ofAnalyticAt u hu) := by
  classical
  let K := {i : J // P i}
  let u : E → ℂ := fun y ↦ ∏ i : K, s i.val y
  refine ⟨u, ?_, ?_⟩
  · intro y
    simp only [u, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i.val, hi, i.property⟩
    · rintro ⟨i, hi, hP⟩
      exact ⟨⟨i,hP⟩, hi⟩
  · intro f g m a y h
    have hs : ∀ i : K, AnalyticAt ℂ (s i.val) y := fun i ↦ h.equations i.val
    have hu : AnalyticAt ℂ u y := by
      simpa only [u, pow_one] using analyticAt_prod_pow hs (fun _ ↦ 1)
    refine ⟨hu, ?_⟩
    have he : ofAnalyticAt u hu = ∏ i : K, ofAnalyticAt (s i.val) (hs i) := by
      have hp : AnalyticAt ℂ (fun y ↦ ∏ i : K, (s i.val y) ^ 1) y := analyticAt_prod_pow hs (fun _ ↦ 1)
      simpa only [u, pow_one] using prod_pow_germ hs (fun _ ↦ 1) hp
    rw [he]
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i hi j hj hij
      exact h.factors.separate (fun heq ↦ hij (Subtype.ext heq))
    · intro i hi
      exact h.factors.reduced i.val

end ComplexGeometry
