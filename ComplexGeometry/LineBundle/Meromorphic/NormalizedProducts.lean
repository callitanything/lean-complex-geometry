module

public import ComplexGeometry.LineBundle.Meromorphic.CommonDenominator
public import ComplexGeometry.LineBundle.Meromorphic.HomogeneousProducts
import ComplexGeometry.LineBundle.Meromorphic.GermProducts
import ComplexGeometry.LineBundle.Meromorphic.ReducedPencil
import ComplexGeometry.Divisor.Jet.QuotientValue

/-!
# Dehomogenization by one nonzero section
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open holomorphicGerms

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {I : Type*} [Fintype I] {D : ℕ}

/-- Normalize a homogeneous product by the corresponding power of its denominator. -/
theorem quotientLinear_homogeneousProduct (t : L.sections) (ht : Dense {x | t.val x ≠ 0})
    (s : I → L.sections) (u : I → ℕ) (hu : ∑ i, u i = D) :
    quotientLinear (L.powSection t D) (dense_powSection ht D) (homogeneousProduct s u hu) =
      ∏ i, meromorphicQuotient (s i) t ht ^ u i := by
  apply Subtype.ext
  funext x
  have he : sectionGerm (L.powSection t D) x = ∏ i, sectionGerm t x ^ u i := by
    apply sectionGerm_eq_product (fun _ ↦ L) (fun _ ↦ t) u
    intro y
    simp [coeff, power, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hu]
  change (meromorphicQuotient (homogeneousProduct s u hu) (L.powSection t D)
      (dense_powSection ht D)).val x =
    meromorphicFunctions.germ E x (∏ i, meromorphicQuotient (s i) t ht ^ u i)
  rw [meromorphicQuotient_apply, sectionGerm_homogeneousProduct, he, map_prod, map_prod,
    map_prod, ← Finset.prod_div_distrib]
  simp only [map_pow, meromorphicFunctions.germ_apply, meromorphicQuotient_apply, div_pow]

variable {k : ℕ}

/-- After dehomogenization, the zeroth exponent has no effect. -/
theorem quotientLinear_padded (s : Fin (k + 1) → L.sections)
    (ht : Dense {x | (s 0).val x ≠ 0})
    (u : Fin (k + 1) → ℕ) (hu : ∑ i, u i = D) :
    quotientLinear (L.powSection (s 0) D) (dense_powSection ht D) (homogeneousProduct s u hu) =
      ∏ i : Fin k, meromorphicQuotient (s i.succ) (s 0) ht ^ u i.succ := by
  have hone : meromorphicQuotient (s 0) (s 0) ht = 1 := by
    simpa using (meromorphicQuotient_eq_constant_iff (s := s 0) ht 1).mpr (one_smul _ _).symm
  rw [quotientLinear_homogeneousProduct, Fin.prod_univ_succ, hone, one_pow, one_mul]

end ComplexGeometry.LineCocycle
