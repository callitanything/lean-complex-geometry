module

import ComplexGeometry.Algebra.Polynomial.MonomialTest
import ComplexGeometry.Algebra.Polynomial.IndependentGenerators
public import ComplexGeometry.Manifold.Canonical.Ring.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import ComplexGeometry.Manifold.Canonical.Section.PowerOperations

/-!
# Independent pluricanonical sections in one positive degree
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Algebra

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [ConnectedSpace M]

/-- The positive homogeneous pieces generate the canonical ring over the scalars. -/
theorem adjoin_positive_canonicalTerms :
    adjoin ℂ {x : canonicalRing E M | ∃ (d : ℕ) (_ : 0 < d)
      (s : canonicalPower E M (d : ℤ)), x = canonicalTerm d s} = ⊤ := by
  apply top_unique
  intro x _
  rw [canonicalRing_sum x]
  apply Subalgebra.sum_mem
  intro d _
  rcases d.eq_zero_or_pos with rfl | hd
  · obtain ⟨c, hc⟩ := canonicalTerm_zero
      (⟨x.val.coeff 0, x.property 0⟩ : canonicalPower E M (↑(0 : ℕ)))
    rw [hc]
    exact Subalgebra.algebraMap_mem _ _
  · exact subset_adjoin ⟨d, hd, _, rfl⟩

omit [CompactSpace M] [ConnectedSpace M] in
private theorem common_degree {n : ℕ} {x : Fin n → canonicalRing E M}
    (h : ∀ i, ∃ (d : ℕ) (_ : 0 < d) (s : canonicalPower E M (d : ℤ)),
      x i = canonicalTerm d s) (hi : AlgebraicIndependent ℂ x) :
    ∃ d : ℕ, 0 < d ∧ ∃ s : Fin n → canonicalPower E M (d : ℤ),
      AlgebraicIndependent ℂ (fun i ↦ canonicalTerm d (s i)) := by
  choose m hm s hs using h
  let d := ∏ i, m i
  have hd : 0 < d := Finset.prod_pos (fun i _ ↦ hm i)
  have hdiv (i) : m i ∣ d := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  choose t ht using hdiv
  have ht' (i) : 0 < t i := by
    by_contra! hle
    have he := Nat.eq_zero_of_le_zero hle
    have h0 := ht i
    rw [he, mul_zero] at h0
    exact hd.ne' h0
  have he (i) : ∃ u : canonicalPower E M (d : ℤ), canonicalTerm d u = x i ^ t i := by
    refine ⟨⟨(s i).val ^ t i, by
      rw [ht i, Nat.cast_mul]
      exact pow_mem_canonicalPower (s i).property _⟩, ?_⟩
    apply canonicalRing_ext
    intro y
    rw [hs i, canonicalRingEval_term, map_pow, canonicalRingEval_term, mul_pow,
      ← map_pow, ← pow_mul]
    conv_rhs => rw [← ht i]
    rfl
  choose u hu using he
  exact ⟨d, hd, u, by simpa only [hu] using algebraicIndependent_positive_powers hi ht'⟩

variable [FiniteDimensional ℂ E]

/-- The required family can be found without finite generation of the canonical ring. -/
theorem exists_independent_canonicalTerms {n : ℕ}
    (hn : (n : Cardinal) ≤ trdeg ℂ (canonicalRing E M)) :
    ∃ d : ℕ, 0 < d ∧ ∃ s : Fin n → canonicalPower E M (d : ℤ),
      AlgebraicIndependent ℂ (fun i ↦ canonicalTerm d (s i)) := by
  obtain ⟨x, hx, hi⟩ := exists_algebraicIndependent_in_generators
    (adjoin_positive_canonicalTerms E M) hn
  exact common_degree E M hx hi

end ComplexGeometry
