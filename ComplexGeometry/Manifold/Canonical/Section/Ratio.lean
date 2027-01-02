module

public import ComplexGeometry.Manifold.Canonical.Ring.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus
import ComplexGeometry.Algebra.Polynomial.Transcendence
import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import ComplexGeometry.Manifold.Canonical.Coordinates.PowerBundle
import ComplexGeometry.Manifold.Canonical.Ring.Torsion
import ComplexGeometry.Manifold.Canonical.Section.PowerIdentity

/-!
# Transcendence degree and ratios of pluricanonical sections

A nonzero term of positive degree is transcendental. To compare two terms of
the same degree m, evaluate at a point where the first section does not vanish
and rescale the variable to send that term to X^m. If the transcendence degree
is at most one, the possible images of the second term form a finite set.
The identity theorem then forces the two sections to be proportional.

Conversely, if each homogeneous part has dimension at most one, evaluation at
a point where some positive-degree term does not vanish embeds the canonical
ring into a polynomial ring in one variable.
-/

public noncomputable section

open Algebra Function Module Polynomial Set
open scoped ContDiff Manifold

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {m : ℕ}

/-- Rescale the variable to normalize a chosen nonvanishing coefficient. -/
theorem exists_normalized_canonicalRingEval (hm : 0 < m)
    (f : canonicalPower E M (m : ℤ)) {x : M} (hx : f.val x ≠ 0) :
    ∃ φ : canonicalRing E M →ₐ[ℂ] ℂ[X], φ (canonicalTerm m f) = X ^ m ∧
      ∀ g : canonicalPower E M (m : ℤ),
        φ (canonicalTerm m g) = C (g.val x / f.val x) * X ^ m := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (f.val x)⁻¹ hm
  let φ := (aeval (C a * X : ℂ[X])).comp (canonicalRingEval E x)
  have hv (g : canonicalPower E M (m : ℤ)) :
      φ (canonicalTerm m g) = C (g.val x / f.val x) * X ^ m := by
    unfold φ
    rw [AlgHom.comp_apply, canonicalRingEval_term, map_mul, aeval_C, map_pow, aeval_X, mul_pow,
      ← map_pow, ha, div_eq_mul_inv, map_mul, mul_assoc]
    rfl
  exact ⟨φ, by rw [hv, div_self hx, map_one, one_mul], hv⟩

theorem transcendental_canonicalTerm (hm : 0 < m)
    {f : canonicalPower E M (m : ℤ)} (hf : f ≠ 0) :
    Transcendental ℂ (canonicalTerm m f) := by
  have hne : f.val ≠ 0 := fun h ↦ hf (Subtype.ext h)
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  obtain ⟨φ, hφ, -⟩ := exists_normalized_canonicalRingEval hm f hx
  exact fun h ↦ (transcendental_X ℂ).pow hm (hφ ▸ h.algHom φ)

variable [FiniteDimensional ℂ E] [ConnectedSpace M]

/-- A ratio with finite image on its domain is constant there. -/
theorem proportional_of_finite_ratio {n : ℤ} {f g : M → ℂ}
    (hf : f ∈ canonicalPower E M n) (hg : g ∈ canonicalPower E M n) (hf0 : f ≠ 0)
    (h : ((fun x ↦ g x / f x) '' {x | f x ≠ 0}).Finite) :
    ∃ c : ℂ, c • f = g := by
  by_contra! hn
  have hd (s : Set ℂ) (hs : s.Finite) : Dense {x | f x ≠ 0 ∧ g x / f x ∉ s} := by
    induction s, hs using Set.Finite.induction_on with
    | empty => simpa using dense_nonzero_canonicalPower hf hf0
    | @insert c s _ _ ih =>
      have hdiff := Submodule.sub_mem _ hg ((canonicalPower E M n).smul_mem c hf)
      have hne : g - c • f ≠ 0 := sub_ne_zero.mpr (hn c).symm
      apply (ih.inter_of_isOpen_right (dense_nonzero_canonicalPower hdiff hne)
        (isOpen_nonzero_canonicalPower hdiff)).mono
      rintro x ⟨⟨hx, hxs⟩, hxc⟩
      refine ⟨hx, fun hmem ↦ ?_⟩
      rcases hmem with he | he
      · exact hxc (sub_eq_zero.mpr ((div_eq_iff hx).mp he))
      · exact hxs he
  obtain ⟨x, hx, he⟩ := (hd _ h).nonempty
  exact he ⟨x, hx, rfl⟩

theorem proportional_of_canonicalRing_trdeg_le_one (h : trdeg ℂ (canonicalRing E M) ≤ 1)
    (hm : 0 < m) {f : canonicalPower E M (m : ℤ)} (hf : f ≠ 0)
    (g : canonicalPower E M (m : ℤ)) : ∃ c : ℂ, c • f = g := by
  have hfin := finite_values_of_trdeg_le_one h (s := canonicalTerm m f)
    ((transcendental_X ℂ).pow hm) (canonicalTerm m g)
  have hinj : Injective (fun c : ℂ ↦ C c * X ^ m) := fun _ _ he ↦
    C_injective (mul_right_cancel₀ (pow_ne_zero _ X_ne_zero) he)
  have hir : ((fun x ↦ g.val x / f.val x) '' {x | f.val x ≠ 0}).Finite := by
    refine (hfin.preimage hinj.injOn).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨φ, he, hv⟩ := exists_normalized_canonicalRingEval hm f hx
    exact ⟨φ, he, hv g⟩
  obtain ⟨c, hc⟩ := proportional_of_finite_ratio f.property g.property
    (fun he ↦ hf (Subtype.ext he)) hir
  exact ⟨c, Subtype.ext hc⟩

variable (E M) [CompactSpace M] [T2Space M]

/-- The canonical ring consists of the scalars exactly when all positive
plurigenera vanish. -/
theorem canonicalRing_eq_bot_iff :
    canonicalRing E M = ⊥ ↔ ∀ m : ℕ, 0 < m → plurigenus E M m = 0 := by
  constructor
  · intro h n hn
    rw [plurigenus_eq_zero_iff]
    apply (Submodule.eq_bot_iff _).mpr
    intro f hf
    have ht := (canonicalTerm n ⟨f, hf⟩).property
    change C f * X ^ n ∈ canonicalRing E M at ht
    rw [h, Algebra.mem_bot] at ht
    obtain ⟨c, hc⟩ := ht
    simpa [Polynomial.algebraMap_apply, coeff_C_mul_X_pow, coeff_C, hn.ne'] using
      (congrArg (fun p : Polynomial (M → ℂ) ↦ p.coeff n) hc.symm)
  · intro h
    apply le_antisymm _ bot_le
    intro p hp
    obtain ⟨c, hc⟩ := eq_const_of_mem_canonicalPower_zero (E := E) (hp 0)
    refine Algebra.mem_bot.mpr ⟨c, ?_⟩
    ext n x
    rw [Polynomial.algebraMap_apply, coeff_C]
    split
    · subst n
      rw [hc]
      rfl
    · have he := (plurigenus_eq_zero_iff E M n).mp (h n (Nat.pos_of_ne_zero ‹n ≠ 0›))
      rw [(Submodule.eq_bot_iff _).mp he _ (hp n)]

theorem canonicalRing_trdeg_eq_zero_iff :
    trdeg ℂ (canonicalRing E M) = 0 ↔ ∀ m : ℕ, 0 < m → plurigenus E M m = 0 := by
  rw [trdeg_eq_zero_iff]
  constructor
  · intro halg n hn
    by_contra h
    obtain ⟨f, hf, hne⟩ := (plurigenus_pos_iff E M n).mp (Nat.pos_of_ne_zero h)
    exact transcendental_canonicalTerm (f := ⟨f, hf⟩) hn
      (fun he ↦ hne (congrArg Subtype.val he)) (Algebra.IsAlgebraic.isAlgebraic _)
  · intro h
    constructor
    intro p
    have hp := IsMemLE.le_iff_mem_imp_mem.mp ((canonicalRing_eq_bot_iff E M).mpr h).le p.property
    rw [Algebra.mem_bot] at hp
    obtain ⟨c, hc⟩ := hp
    rw [show p = algebraMap ℂ (canonicalRing E M) c from Subtype.ext hc.symm]
    exact isAlgebraic_algebraMap _

/-- A point off the zero set of a single positive-degree section detects
all sections when every plurigenus is at most one. -/
theorem canonicalRingEval_injective_of_le_one
    (h : ∀ n : ℕ, 0 < n → plurigenus E M n ≤ 1) (hm : 0 < m)
    {f : M → ℂ} (hf : f ∈ canonicalPower E M (m : ℤ)) {x : M} (hx : f x ≠ 0) :
    Injective (canonicalRingEval E x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  apply Subtype.ext
  change p.val = (0 : Polynomial (M → ℂ))
  ext n y
  have hx0 : p.val.coeff n x = 0 := by rw [← coeff_canonicalRingEval, hp, coeff_zero]
  let V := canonicalPower E M ((n * m : ℕ) : ℤ)
  have hf' : f ^ n ∈ V := by
    simpa only [V, Nat.cast_mul, mul_comm (m : ℤ)] using pow_mem_canonicalPower hf n
  have hfn : (⟨f ^ n, hf'⟩ : V) ≠ 0 :=
    fun he ↦ pow_ne_zero n hx (congrFun (congrArg Subtype.val he) x)
  have hv := finiteDimensional_canonicalPower E M ((n * m : ℕ) : ℤ)
  have hdim : finrank ℂ V = 1 := by
    have hpos : 0 < finrank ℂ V := finrank_pos_iff_exists_ne_zero.mpr ⟨_, hfn⟩
    apply le_antisymm _ hpos
    change plurigenus E M (n * m) ≤ 1
    rcases Nat.eq_zero_or_pos (n * m) with h0 | hpos'
    · rw [h0, plurigenus_zero]
    · exact h _ hpos'
  have hg : p.val.coeff n ^ m ∈ V := by
    simpa only [V, Nat.cast_mul] using pow_mem_canonicalPower (p.property n) m
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hfn).mp hdim ⟨_, hg⟩
  have he (z : M) : c * f z ^ n = p.val.coeff n z ^ m := congrFun (congrArg Subtype.val hc) z
  have hc0 : c = 0 := (mul_eq_zero.mp ((he x).trans (by rw [hx0, zero_pow hm.ne']))).resolve_right
    (pow_ne_zero n hx)
  rw [coeff_zero, Pi.zero_apply]
  exact of_not_not fun hn ↦ pow_ne_zero m hn ((he y).symm.trans (by rw [hc0, zero_mul]))

theorem canonicalRing_trdeg_le_one_iff :
    trdeg ℂ (canonicalRing E M) ≤ 1 ↔ ∀ m : ℕ, 0 < m → plurigenus E M m ≤ 1 := by
  constructor
  · intro h n hn
    by_cases hz : plurigenus E M n = 0
    · omega
    obtain ⟨f, hf, hne⟩ := (plurigenus_pos_iff E M n).mp (Nat.pos_of_ne_zero hz)
    exact finrank_le_one (⟨f, hf⟩ : canonicalPower E M (n : ℤ))
      (proportional_of_canonicalRing_trdeg_le_one h hn (fun he ↦ hne (congrArg Subtype.val he)))
  · intro h
    by_cases hz : ∀ n : ℕ, 0 < n → plurigenus E M n = 0
    · rw [(canonicalRing_trdeg_eq_zero_iff E M).mpr hz]
      exact zero_le
    push Not at hz
    obtain ⟨n, hn, hne⟩ := hz
    obtain ⟨f, hf, hf0⟩ := (plurigenus_pos_iff E M n).mp (Nat.pos_of_ne_zero hne)
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hf0
    have hi := canonicalRingEval_injective_of_le_one E M h hn hf hx
    have hle :=
      lift_trdeg_le_of_injective (R := ℂ) (A := canonicalRing E M) (A' := ℂ[X]) (canonicalRingEval E x) hi
    simpa only [Polynomial.trdeg_of_isDomain, Cardinal.lift_one, Cardinal.lift_le_one_iff] using hle

end ComplexGeometry
