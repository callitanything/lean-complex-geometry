module

import ComplexGeometry.Manifold.Canonical.Section.PowerIdentity
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import ComplexGeometry.Manifold.Canonical.Section.Power
import ComplexGeometry.Manifold.Canonical.Ring.Torsion

/-!
# The canonical ring of a complex manifold

The indeterminate records the degree. Its coefficients are sections expressed
in the preferred frames, not necessarily holomorphic scalar functions. Thus
ordinary polynomial multiplication implements the graded multiplication of
sections. On a compact connected base the degree-zero part is exactly the
constants, as in Barth, Hulek, Peters and Van de Ven, Compact Complex Surfaces,
second edition, I §7, p. 29.
-/

@[expose] public noncomputable section

open Function Polynomial
open scoped Manifold ContDiff

namespace ComplexGeometry

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Finite sums of sections of nonnegative canonical powers. -/
def canonicalRing : Subalgebra ℂ (Polynomial (M → ℂ)) where
  carrier := {p | ∀ n : ℕ, p.coeff n ∈ canonicalPower E M (n : ℤ)}
  add_mem' := by
    intro p q hp hq n
    rw [coeff_add]
    exact Submodule.add_mem _ (hp n) (hq n)
  mul_mem' := by
    intro p q hp hq n
    rw [coeff_mul]
    apply Submodule.sum_mem
    rintro ⟨i, j⟩ hij
    obtain rfl : i + j = n := Finset.mem_antidiagonal.mp hij
    simpa only [Nat.cast_add] using mul_mem_canonicalPower (hp i) (hq j)
  algebraMap_mem' := by
    intro c n
    rw [Polynomial.algebraMap_apply, coeff_C]
    split
    · subst n
      rw [Nat.cast_zero]
      rw [Algebra.algebraMap_eq_smul_one]
      exact (canonicalPower E M 0).smul_mem c one_mem_canonicalPower
    · exact Submodule.zero_mem _

variable {E M}

theorem mem_canonicalRing_iff {p : Polynomial (M → ℂ)} :
    p ∈ canonicalRing E M ↔ ∀ n : ℕ, p.coeff n ∈ canonicalPower E M (n : ℤ) :=
  Iff.rfl

/-- A nonzero product is detected in top degree. The ambient polynomial ring
usually has zero divisors. -/
instance canonicalRing_isDomain [FiniteDimensional ℂ E] [ConnectedSpace M] :
    IsDomain (canonicalRing E M) := by
  refine (isDomain_iff_noZeroDivisors_and_nontrivial (canonicalRing E M)).mpr ⟨⟨?_⟩, inferInstance⟩
  intro p q hpq
  by_contra! h
  have hp : p.val ≠ 0 := fun he ↦ h.1 (Subtype.ext he)
  have hq : q.val ≠ 0 := fun he ↦ h.2 (Subtype.ext he)
  have he : p.val * q.val = 0 := congrArg Subtype.val hpq
  have hne := mul_ne_zero_canonicalPower (p.property p.val.natDegree)
    (q.property q.val.natDegree) (leadingCoeff_ne_zero.mpr hp) (leadingCoeff_ne_zero.mpr hq)
  apply hne
  rw [coeff_natDegree, coeff_natDegree, ← coeff_mul_degree_add_degree, he, coeff_zero]

/-- The inclusion of the degree-n summand. -/
def canonicalTerm (n : ℕ) (f : canonicalPower E M (n : ℤ)) : canonicalRing E M :=
  ⟨C f.val * X ^ n, by
    intro i
    rw [coeff_C_mul_X_pow]
    split
    · subst i
      exact f.property
    · exact Submodule.zero_mem _⟩

@[simp]
theorem canonicalTerm_val (n : ℕ) (f : canonicalPower E M (n : ℤ)) :
    (canonicalTerm n f).val = C f.val * X ^ n := rfl

/-- Read all the coefficients at one point, keeping the degree variable. -/
def canonicalRingEval (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] (x : M) :
    canonicalRing E M →ₐ[ℂ] Polynomial ℂ :=
  (mapAlgHom (Pi.evalAlgHom ℂ (fun _ : M ↦ ℂ) x)).comp (canonicalRing E M).val

@[simp]
theorem coeff_canonicalRingEval (x : M) (p : canonicalRing E M) (n : ℕ) :
    (canonicalRingEval E x p).coeff n = p.val.coeff n x := by
  exact coeff_map (p := p.val) (Pi.evalRingHom (fun _ : M ↦ ℂ) x) n

@[simp]
theorem canonicalRingEval_term (x : M) (n : ℕ) (f : canonicalPower E M (n : ℤ)) :
    canonicalRingEval E x (canonicalTerm n f) = C (f.val x) * X ^ n := by
  ext i
  simp only [coeff_canonicalRingEval, canonicalTerm_val, coeff_C_mul_X_pow]
  split <;> rfl

theorem canonicalRing_ext {p q : canonicalRing E M}
    (h : ∀ x : M, canonicalRingEval E x p = canonicalRingEval E x q) : p = q := by
  apply Subtype.ext
  ext n x
  rw [← coeff_canonicalRingEval, h, coeff_canonicalRingEval]

/-- Homogeneous terms generate the ring additively. -/
theorem canonicalRing_sum (p : canonicalRing E M) :
    p = ∑ n ∈ p.val.support, canonicalTerm n ⟨p.val.coeff n, p.property n⟩ := by
  apply Subtype.ext
  change p.val = (canonicalRing E M).val _
  rw [map_sum]
  exact p.val.as_sum_support_C_mul_X_pow

/-- The degree-zero part in the compact connected case. -/
theorem canonicalTerm_zero [CompactSpace M] [PreconnectedSpace M]
    (f : canonicalPower E M ((0 : ℕ) : ℤ)) :
    ∃ c : ℂ, canonicalTerm 0 f = algebraMap ℂ (canonicalRing E M) c := by
  obtain ⟨c, hc⟩ := eq_const_of_mem_canonicalPower_zero f.property
  refine ⟨c, Subtype.ext ?_⟩
  change C f.val * X ^ 0 = algebraMap ℂ (Polynomial (M → ℂ)) c
  rw [pow_zero, mul_one, Polynomial.algebraMap_apply, hc]
  rfl

end ComplexGeometry
