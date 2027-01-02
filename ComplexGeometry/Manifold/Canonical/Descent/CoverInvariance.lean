module

public import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
public import ComplexGeometry.Manifold.Canonical.Ring.RingPullback
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import ComplexGeometry.Manifold.Covering.FiniteCover
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Invariance of Kodaira dimension under an unramified covering

For each homogeneous term upstairs the fiber polynomial gives a monic
equation over the canonical ring downstairs. Thus pullback is integral and
the transcendence degrees agree. This proves the unramified case of Barth,
Hulek, Peters and Van de Ven, Compact Complex Surfaces, second edition, I.7.4.
No normality of the covering or finite generation of the canonical rings
is required.
-/

public section

open Algebra Function Polynomial
open scoped ContDiff Manifold

namespace ComplexGeometry

private theorem isIntegralElem_of_equation {R S : Type*} [CommRing R] [CommRing S]
    {F : R →+* S} {x : S} (d : ℕ) (a : ℕ → R) (ha : a d = 1)
    (he : ∑ j ∈ Finset.range (d + 1), F (a j) * x ^ j = 0) :
    F.IsIntegralElem x := by
  refine ⟨∑ j ∈ Finset.range (d + 1), C (a j) * X ^ j,
    monic_of_natDegree_le_of_coeff_eq_one d ?_ ?_, ?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j < i := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hi
    simp [hji.ne']
  · rw [finsetSum_coeff, Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (by omega))]
    · simp [ha]
    · intro i _ hi
      simp [hi.symm]
  · simpa only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X] using he

private theorem homogenized_eq_zero {p : ℂ[X]} {z : ℂ} {d : ℕ}
    (hp : p.natDegree = d) (hz : p.eval z = 0) (t : ℂ[X]) :
    ∑ j ∈ Finset.range (d + 1), C (p.coeff j) * t ^ (d - j) * (C z * t) ^ j = 0 := by
  rw [eval_eq_sum_range, hp] at hz
  calc
    _ = C (∑ j ∈ Finset.range (d + 1), p.coeff j * z ^ j) * t ^ d := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [map_mul, map_pow, mul_pow, ← Nat.sub_add_cancel hj', pow_add]
      rw [Nat.sub_add_cancel hj']
      ring
    _ = 0 := by rw [hz, map_zero, zero_mul]

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  [FiniteDimensional ℂ E]

/-- An injective integral pullback suffices for equality of Kodaira dimensions. -/
theorem kodairaDimension_eq_of_integral [ConnectedSpace M] [Nonempty N]
    (F : canonicalRing E N →ₐ[ℂ] canonicalRing E M)
    (hi : Injective F)
    (hf : RingHom.IsIntegral (R := canonicalRing E N) (A := canonicalRing E M) F.toRingHom) :
    kodairaDimension E M = kodairaDimension E N := by
  let := F.toRingHom.toAlgebra
  have : IsScalarTower ℂ (canonicalRing E N) (canonicalRing E M) :=
    .of_algebraMap_eq fun c ↦ (F.commutes c).symm
  have : FaithfulSMul (canonicalRing E N) (canonicalRing E M) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  have : Algebra.IsIntegral (canonicalRing E N) (canonicalRing E M) := ⟨hf⟩
  have he := lift_trdeg_add_eq ℂ (canonicalRing E N) (canonicalRing E M)
  have hz : trdeg (canonicalRing E N) (canonicalRing E M) = 0 :=
    trdeg_eq_zero_iff.mpr Algebra.IsIntegral.isAlgebraic
  rw [hz, Cardinal.lift_zero, add_zero] at he
  have he' := congrArg Cardinal.toENat he
  rw [Cardinal.toENat_lift, Cardinal.toENat_lift] at he'
  unfold kodairaDimension
  rw [he']

variable {φ : M → N} (hφ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ)

namespace HasLocalSheets

variable {d : ℕ} (h : HasLocalSheets E φ d)

include h in
theorem canonicalTerm_isIntegral (n : ℕ) (g : canonicalPower E M (n : ℤ)) :
    RingHom.IsIntegralElem (R := canonicalRing E N) (A := canonicalRing E M)
      (canonicalRingPullback hφ.contMDiff).toRingHom (canonicalTerm n g) := by
  let f (j : ℕ) : canonicalPower E N ((n * (d - j) : ℕ) : ℤ) :=
    ⟨fun y ↦ (h.fiberPolynomial g y).coeff j, by
      rw [Nat.cast_mul]
      exact h.coeff_fiberPolynomial_mem hφ g j⟩
  let a (j : ℕ) := canonicalTerm (n * (d - j)) (f j)
  have ha : a d = 1 := by
    apply canonicalRing_ext
    intro y
    rw [map_one, canonicalRingEval_term]
    have hc := (h.monic_fiberPolynomial g y).coeff_natDegree
    rw [h.natDegree_fiberPolynomial g y] at hc
    simp [f, hc]
  refine isIntegralElem_of_equation (R := canonicalRing E N) (S := canonicalRing E M)
    (F := (canonicalRingPullback hφ.contMDiff).toRingHom) (x := canonicalTerm n g) d a ha ?_
  apply canonicalRing_ext
  intro x
  let J := mapJacobian E φ x (φ x) x
  have hJ : J ≠ 0 := mapJacobian_ne_zero (hφ x) (mem_chart_source E x) (mem_chart_source E (φ x))
  let T := C (J ^ n) * X ^ n
  have hT : canonicalRingEval E x (canonicalTerm n g) =
      C (value E φ n g.val x) * T := by
    rw [canonicalRingEval_term, value, zpow_natCast]
    change C (g.val x) * X ^ n = C (g.val x / J ^ n) * (C (J ^ n) * X ^ n)
    rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero _ hJ)]
  rw [map_zero, map_sum]
  refine Eq.trans ?_ (homogenized_eq_zero (h.natDegree_fiberPolynomial g (φ x))
    (h.eval_fiberPolynomial g x) T)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, hT]
  congr 1
  change canonicalRingEval E x (canonicalRingPullback hφ.contMDiff
    (canonicalTerm (n * (d - j)) (f j))) = _
  rw [canonicalRingPullback_term, canonicalRingEval_term, pluricanonicalPullback_val,
    powerPullback, zpow_natCast]
  simp only [T, f, J, mul_pow, ← map_pow, ← pow_mul, ← mul_assoc, ← map_mul]
  rw [mul_comm (mapJacobian E φ x (φ x) x ^ _)]

include h in
theorem canonicalRingPullback_isIntegral :
    RingHom.IsIntegral (R := canonicalRing E N) (A := canonicalRing E M)
      (canonicalRingPullback hφ.contMDiff).toRingHom := by
  let := (canonicalRingPullback hφ.contMDiff).toRingHom.toAlgebra
  intro p
  change IsIntegral (canonicalRing E N) p
  rw [canonicalRing_sum p]
  refine IsIntegral.sum (R := canonicalRing E N) (fun n ↦
    canonicalTerm n ⟨p.val.coeff n, p.property n⟩) ?_
  intro n _
  exact h.canonicalTerm_isIntegral hφ n ⟨p.val.coeff n, p.property n⟩

end HasLocalSheets

variable [CompactSpace M] [T2Space M] [Nonempty M] [T2Space N] [PreconnectedSpace N]

theorem canonicalRingPullback_isIntegral_of_compact_localDiffeomorph :
    RingHom.IsIntegral (R := canonicalRing E N) (A := canonicalRing E M)
      (canonicalRingPullback hφ.contMDiff).toRingHom := by
  obtain ⟨d, _, h⟩ := exists_finite_local_sheets hφ
  exact HasLocalSheets.canonicalRingPullback_isIntegral hφ (d := d) h

include hφ in
/-- Kodaira dimension is invariant under finite unramified coverings of
compact connected complex manifolds. Finiteness follows from compactness. -/
theorem kodairaDimension_eq_of_compact_localDiffeomorph [PreconnectedSpace M] :
    kodairaDimension E M = kodairaDimension E N := by
  have : ConnectedSpace M := ⟨‹Nonempty M›⟩
  have : Nonempty N := Nonempty.map φ ‹Nonempty M›
  apply kodairaDimension_eq_of_integral (canonicalRingPullback hφ.contMDiff)
  · exact canonicalRingPullback_injective hφ.contMDiff
      (surjective_of_compact_localDiffeomorph hφ)
  · exact canonicalRingPullback_isIntegral_of_compact_localDiffeomorph hφ

end ComplexGeometry
