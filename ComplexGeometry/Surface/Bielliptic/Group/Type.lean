module

public import ComplexGeometry.Algebra.Lattice.Complex.IndependentPeriod
public import ComplexGeometry.Algebra.Lattice.Complex.PlaneTorsion
public import ComplexGeometry.Surface.Bielliptic.Group.MixedPeriods

/-!
# The seven orders of the two generators of a bi-elliptic action

On the horizontal elliptic curve the rotation generator supplies a
torsion point outside the extra translation group. The latter is thus
a proper subgroup of the points killed by a prime.
-/

@[expose] public noncomputable section

namespace ComplexGeometry

/-- Rotation order and order of the independent translation. -/
def BiellipticType (n m : ℕ) : Prop :=
  (n = 2 ∧ (m = 1 ∨ m = 2)) ∨ (n = 3 ∧ (m = 1 ∨ m = 3)) ∨
  (n = 4 ∧ (m = 1 ∨ m = 2)) ∨ (n = 6 ∧ m = 1)

namespace BiellipticType

variable {n m : ℕ}

theorem one_lt (h : BiellipticType n m) : 1 < n := by unfold BiellipticType at h; omega

theorem pos (h : BiellipticType n m) : 0 < m := by unfold BiellipticType at h; omega

end BiellipticType

variable (L : Submodule ℤ (ℂ × ℂ)) [DiscreteTopology L] [IsZLattice ℝ L]
  {n : ℕ} {c b : ℂ} (hc : IsPrimitiveRoot c n) (h : ∀ x ∈ L, (x.1, c * x.2) ∈ L)
  (hb : n • b ∈ axisPeriods L) (hfree : ∀ k : ℕ, (axisPeriods L).mkQ (k • b) ∈ mixedPeriods L → n ∣ k)

include hc h hb hfree in
private theorem extra_period_of_prime {p l : ℕ} (hp : p.Prime) (hl : 0 < l) (hn : n = p * l) :
    ∃ t ∈ mixedPeriods L, (addOrderOf t = 1 ∨ addOrderOf t = p) ∧
      ∀ x ∈ mixedPeriods L, ∃ k : ℕ, k < addOrderOf t ∧ x = k • t := by
  have hh := axis_multiple_of_dvd L hc h hn hp.one_lt hl
  have : IsZLattice ℝ (axisPeriods L) := full_axisPeriods L hp.pos hh
  refine exists_independent_period hp (card_torsion_plane _ _ hp.pos)
    _ ?_ ((axisPeriods L).mkQ (l • b)) ?_ ?_
  · intro x hx
    obtain ⟨z, rfl⟩ := (axisPeriods L).mkQ_surjective x
    obtain ⟨v, hv⟩ := (mem_mixedPeriods L).mp hx
    rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hh (z, v) hv
  · rw [← map_nsmul, ← mul_smul, ← hn, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hb
  · intro he
    have hh := Nat.le_of_dvd hl (hfree l he)
    have := hp.one_lt
    nlinarith

include hc h hb hfree in
theorem exists_mixed_generator (hn : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6) :
    ∃ t ∈ mixedPeriods L, BiellipticType n (addOrderOf t) ∧
      ∀ x ∈ mixedPeriods L, ∃ k : ℕ, k < addOrderOf t ∧ x = k • t := by
  rcases hn with hn|hn|hn|hn
  · obtain ⟨t, ht, ho, hg⟩ := extra_period_of_prime L hc h hb hfree
      (p := 2) (l := 1) (by decide) (by decide) hn
    exact ⟨t, ht, .inl ⟨hn, ho⟩, hg⟩
  · obtain ⟨t, ht, ho, hg⟩ := extra_period_of_prime L hc h hb hfree
      (p := 3) (l := 1) (by decide) (by decide) hn
    exact ⟨t, ht, .inr (.inl ⟨hn, ho⟩), hg⟩
  · obtain ⟨t, ht, ho, hg⟩ := extra_period_of_prime L hc h hb hfree
      (p := 2) (l := 2) (by decide) (by decide) hn
    exact ⟨t, ht, .inr (.inr (.inl ⟨hn, ho⟩)), hg⟩
  · refine ⟨0, (mixedPeriods L).zero_mem, .inr (.inr (.inr ⟨hn, addOrderOf_zero⟩)), ?_⟩
    intro x hx
    obtain ⟨z, rfl⟩ := (axisPeriods L).mkQ_surjective x
    obtain ⟨v, hv⟩ := (mem_mixedPeriods L).mp hx
    refine ⟨0, by simp, ?_⟩
    rw [zero_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact axis_mem_of_six L hc h hn (z, v) hv

end ComplexGeometry
