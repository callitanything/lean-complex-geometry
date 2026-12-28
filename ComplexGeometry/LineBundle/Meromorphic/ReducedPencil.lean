module

public import ComplexGeometry.LineBundle.Meromorphic.MeromorphicDenominator
public import ComplexGeometry.LineBundle.Meromorphic.MeromorphicQuotient

/-!
# A pencil of sections for every meromorphic function
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open holomorphicGerms MeromorphicFunction

namespace LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M] {x : M} {i : ι} {L : LineCocycle E M ι}
  {s t : L.sections}

/-- The same line presents both terms. The two local equations are
relatively prime in every holomorphic local ring. -/
theorem exists_reduced_sections (F : meromorphicFunctions E M) :
    ∃ (A : LineCocycle E M M) (p q : A.sections) (hq : Dense {x | q.val x ≠ 0}),
      meromorphicQuotient p q hq = F ∧
      ∀ x, IsRelPrime (sectionGerm p x) (sectionGerm q x) := by
  obtain ⟨D, u, h⟩ := exists_cartier_denominator F
  obtain ⟨p, hp⟩ := exists_numerator_section h
  have hp' (x : M) : sectionGerm p x = ofFun (h (D.indexAt x) x (D.mem_domain x)).first := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [(D.domain (D.indexAt x)).isOpen.mem_nhds (D.mem_domain x)] with y hy
    exact hp _ y hy
  have hq' (x : M) : sectionGerm D.canonicalSection x =
      ofFun (h (D.indexAt x) x (D.mem_domain x)).second := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [(D.domain (D.indexAt x)).isOpen.mem_nhds (D.mem_domain x)] with y hy
    exact D.coeff_canonicalSection hy
  refine ⟨D.line, p, D.canonicalSection, D.dense_ne_zero, ?_, ?_⟩
  · apply Subtype.ext
    funext x
    rw [meromorphicQuotient_apply, hp', hq']
    exact (h _ x (D.mem_domain x)).quotient.symm
  · intro x
    rw [hp', hq']
    exact (h _ x (D.mem_domain x)).relativelyPrime

theorem meromorphicQuotient_eq_constant_iff (ht : Dense {y | t.val y ≠ 0}) (c : ℂ) :
    meromorphicQuotient s t ht = algebraMap ℂ (meromorphicFunctions E M) c ↔ s = c • t := by
  constructor
  · intro h
    apply Subtype.ext
    funext x
    have he := congrFun (congrArg Subtype.val h) x
    change toFraction E x (sectionGerm s x) / toFraction E x (sectionGerm t x) =
      algebraMap ℂ (meromorphicGerms E x) c at he
    rw [div_eq_iff (toFraction_eq_zero_iff.not.mpr (sectionGerm_ne_zero_of_dense ht x)),
      ← (toFraction E x).commutes, ← map_mul, injective_toFraction.eq_iff] at he
    have := congrArg value he
    rw [value_sectionGerm, map_mul, value_sectionGerm, AlgHom.commutes] at this
    exact this
  · rintro rfl
    apply Subtype.ext
    funext x
    have hc : sectionGerm (c • t) x =
        algebraMap ℂ (holomorphicGerms E x) c * sectionGerm t x := by
      apply Subtype.ext
      apply Germ.coe_eq.mpr
      filter_upwards with y
      change L.factor _ _ _ * (c * t.val y) = c * (L.factor _ _ _ * t.val y)
      ring
    rw [meromorphicQuotient_apply, hc, map_mul, AlgHom.commutes,
      mul_div_cancel_right₀ _ (toFraction_eq_zero_iff.not.mpr (sectionGerm_ne_zero_of_dense ht x))]
    rfl

end LineCocycle

end ComplexGeometry
