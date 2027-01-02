module

public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
import ComplexGeometry.Manifold.Canonical.Section.PowerDivision
public import ComplexGeometry.Manifold.Canonical.Ring.Order
import ComplexGeometry.Manifold.Canonical.Ring.Torsion
import ComplexGeometry.Manifold.Canonical.Section.Ratio
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# The period of the plurigenera in Kodaira dimension zero

If the plurigenera are bounded, nonempty degrees are closed under
nonnegative differences by holomorphic division. They are therefore
the multiples of a single integer, and in Kodaira dimension zero the
canonical ring is generated freely by one homogeneous section.
The generator can have zeros. Its degree need not imply a trivial
power of the canonical bundle on a nonminimal manifold.
-/

public noncomputable section

open Function Module Polynomial
open scoped Manifold ContDiff

namespace ComplexGeometry

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The first positive degree with positive `plurigenus`, or zero if none exists.
On a compact Hausdorff complex manifold with finite-dimensional model, this is
the first positive degree with a nonzero pluricanonical form, or zero when no
such form exists. In general, `Module.finrank` is zero for an infinite-dimensional
space, so positivity need not detect nonzero sections. -/
@[expose] def firstPluricanonicalDegree : ℕ :=
  sInf {n : ℕ | 0 < n ∧ 0 < plurigenus E M n}


theorem firstPluricanonicalDegree_le {m : ℕ} (hm : 0 < m) (hp : 0 < plurigenus E M m) :
    firstPluricanonicalDegree E M ≤ m :=
  Nat.sInf_le ⟨hm, hp⟩

variable [CompactSpace M] [ConnectedSpace M]

theorem plurigenus_firstPluricanonicalDegree_pos :
    0 < plurigenus E M (firstPluricanonicalDegree E M) := by
  by_cases h : {n : ℕ | 0 < n ∧ 0 < plurigenus E M n}.Nonempty
  · exact (Nat.sInf_mem h).2
  · simp [firstPluricanonicalDegree, Set.not_nonempty_iff_eq_empty.mp h]

variable [FiniteDimensional ℂ E] [T2Space M]

theorem firstPluricanonicalDegree_eq_zero_iff :
    firstPluricanonicalDegree E M = 0 ↔ kodairaDimension E M = ⊥ := by
  rw [kodairaDimension_eq_bot_iff]
  constructor
  · intro h m hm
    by_contra hn
    have he : {n : ℕ | 0 < n ∧ 0 < plurigenus E M n}.Nonempty :=
      ⟨m, hm, Nat.pos_of_ne_zero hn⟩
    exact (show 0 < firstPluricanonicalDegree E M from (Nat.sInf_mem he).1).ne' h
  · intro h
    by_contra hn
    exact (plurigenus_firstPluricanonicalDegree_pos E M).ne' (h _ (Nat.pos_of_ne_zero hn))

theorem plurigenus_sub_pos_of_kodairaDimension_le_zero
    (h : kodairaDimension E M ≤ 0) {m n : ℕ}
    (hm : 0 < plurigenus E M m) (hn : 0 < plurigenus E M n) :
    0 < plurigenus E M (n - m) := by
  rcases le_or_gt n m with hle | hlt
  · simp [Nat.sub_eq_zero_of_le hle]
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simpa using hn
  exact plurigenus_sub_pos_of_common_multiple E M hm hn hpos hlt (Nat.mul_comm _ _)
    ((kodairaDimension_le_zero_iff E M).mp h _ (Nat.mul_pos (lt_trans hpos hlt) hpos))

theorem plurigenus_pos_iff_firstPluricanonicalDegree_dvd
    (h : kodairaDimension E M ≤ 0) (m : ℕ) :
    0 < plurigenus E M m ↔ firstPluricanonicalDegree E M ∣ m := by
  have hp := plurigenus_firstPluricanonicalDegree_pos E M
  constructor
  · intro hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm'
      · exact dvd_zero _
      have hd := firstPluricanonicalDegree_le E M hm' hm
      have hn : 0 < firstPluricanonicalDegree E M := by
        rw [Nat.pos_iff_ne_zero, Ne, firstPluricanonicalDegree_eq_zero_iff, kodairaDimension_eq_bot_iff]
        exact fun hall ↦ hm.ne' (hall m hm')
      have hdiv := ih _ (Nat.sub_lt hm' hn)
        (plurigenus_sub_pos_of_kodairaDimension_le_zero E M h hp hm)
      simpa only [Nat.sub_add_cancel hd] using dvd_add hdiv (dvd_refl _)
  · rintro ⟨k, rfl⟩
    rw [Nat.mul_comm]
    have hl := plurigenus_mul_lower_bound E M hp k
    omega

theorem plurigenus_of_kodairaDimension_le_zero (h : kodairaDimension E M ≤ 0) (m : ℕ) :
    plurigenus E M m = if firstPluricanonicalDegree E M ∣ m then 1 else 0 := by
  simp only [← plurigenus_pos_iff_firstPluricanonicalDegree_dvd E M h]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hl := (kodairaDimension_le_zero_iff E M).mp h m hm
  split <;> omega

theorem firstPluricanonicalDegree_eq_order_of_torsion {d : ℕ}
    (hd : 0 < d) (ht : (d : ℤ) ∈ trivialDegrees E M) :
    firstPluricanonicalDegree E M = canonicalOrder E M := by
  have h := kodairaDimension_eq_zero_of_torsion E M hd ht
  have he (n : ℕ) : firstPluricanonicalDegree E M ∣ n ↔ canonicalOrder E M ∣ n := by
    rw [← plurigenus_pos_iff_firstPluricanonicalDegree_dvd E M h.le, plurigenus,
      finrank_canonicalPower_of_torsion hd ht, mem_trivialDegrees_iff_order_dvd]
    rw [Int.natCast_dvd_natCast]
    split <;> simp_all
  exact Nat.dvd_antisymm ((he _).mpr (dvd_refl _)) ((he _).mp (dvd_refl _))

/-- The first nonzero positive-degree summand freely generates the entire
canonical ring when Kodaira dimension is zero. -/
theorem bijective_aeval_firstPluricanonicalDegree (h : kodairaDimension E M = 0)
    (f : canonicalPower E M (firstPluricanonicalDegree E M : ℤ)) (hf : f ≠ 0) :
    Bijective (aeval (R := ℂ) (canonicalTerm (firstPluricanonicalDegree E M) f)) := by
  let d := firstPluricanonicalDegree E M
  have hd : 0 < d := by
    rw [Nat.pos_iff_ne_zero, Ne, firstPluricanonicalDegree_eq_zero_iff, h]
    exact WithBot.coe_ne_bot
  have hi := transcendental_iff_injective.mp (transcendental_canonicalTerm hd hf)
  refine ⟨hi, ?_⟩
  let F := aeval (R := ℂ) (canonicalTerm d f)
  have hterm (n : ℕ) (g : canonicalPower E M (n : ℤ)) : canonicalTerm n g ∈ F.range := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨c, hc⟩ := canonicalTerm_zero g
      exact ⟨C c, (aeval_C _ _).trans hc.symm⟩
    by_cases hg : g = 0
    · have hzero : canonicalTerm n g = 0 := by
        apply Subtype.ext
        simp [hg]
      rw [hzero]
      exact F.range.zero_mem
    have hpos : 0 < plurigenus E M n := (plurigenus_pos_iff E M n).mpr
      ⟨g.val, g.property, fun he ↦ hg (Subtype.ext he)⟩
    obtain ⟨k, rfl⟩ : d ∣ n :=
      (plurigenus_pos_iff_firstPluricanonicalDegree_dvd E M h.le _).mp hpos
    let f' : canonicalPower E M ((d * k : ℕ) : ℤ) := ⟨f.val ^ k, by
      rw [Nat.cast_mul]; exact pow_mem_canonicalPower f.property k⟩
    have hne : f.val ≠ 0 := fun he ↦ hf (Subtype.ext he)
    have hne' : f' ≠ 0 := by
      obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
      exact fun he ↦ pow_ne_zero k hx (congrFun (congrArg Subtype.val he) x)
    obtain ⟨c, hc⟩ := proportional_of_canonicalRing_trdeg_le_one
      ((kodairaDimension_le_zero_iff_trdeg E M).mp h.le) hn hne' g
    refine ⟨monomial k c, ?_⟩
    rw [← hc]
    apply Subtype.ext
    change ((aeval (R := ℂ) (canonicalTerm d f) (monomial k c)).val) = _
    rw [aeval_monomial, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap,
      canonicalTerm_val, canonicalTerm_val, Polynomial.algebraMap_apply, mul_pow, ← pow_mul,
      ← map_pow, ← mul_assoc, ← map_mul]
    rfl
  intro p
  change p ∈ F.range
  rw [canonicalRing_sum p]
  exact F.range.sum_mem fun n _ ↦ hterm n _

theorem kodairaDimension_eq_zero_iff_polynomial :
    kodairaDimension E M = 0 ↔ Nonempty (ℂ[X] ≃ₐ[ℂ] canonicalRing E M) := by
  constructor
  · intro h
    obtain ⟨f, hf, hne⟩ := (plurigenus_pos_iff E M _).mp
      (plurigenus_firstPluricanonicalDegree_pos E M)
    exact ⟨AlgEquiv.ofBijective _
      (bijective_aeval_firstPluricanonicalDegree E M h ⟨f, hf⟩
        (fun he ↦ hne (congrArg Subtype.val he)))⟩
  · rintro ⟨e⟩
    have h₁ := lift_trdeg_le_of_injective (R := ℂ)
      (A := canonicalRing E M) (A' := ℂ[X]) e.symm.toAlgHom e.symm.injective
    have h₂ := lift_trdeg_le_of_injective (R := ℂ)
      (A := ℂ[X]) (A' := canonicalRing E M) e.toAlgHom e.injective
    have he : Algebra.trdeg ℂ (canonicalRing E M) = 1 := by
      apply Cardinal.lift_injective
      simpa only [Polynomial.trdeg_of_isDomain, Cardinal.lift_one] using h₁.antisymm h₂
    simp [kodairaDimension, he]

end ComplexGeometry
