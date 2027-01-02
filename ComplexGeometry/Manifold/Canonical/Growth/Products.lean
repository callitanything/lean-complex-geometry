module

public import ComplexGeometry.Manifold.Canonical.Ring.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus
import ComplexGeometry.Manifold.Canonical.Coordinates.PowerBundle

/-!
# Monomials of fixed total degree as pluricanonical sections
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module Polynomial

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

/-- Linear inclusion of one homogeneous piece. -/
def canonicalTermLinear (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M] (d : ℕ) :
    canonicalPower E M (d : ℤ) →ₗ[ℂ] canonicalRing E M where
  toFun := canonicalTerm d
  map_add' s t := by
    apply Subtype.ext
    change C (s.val + t.val) * X ^ d = C s.val * X ^ d + C t.val * X ^ d
    rw [map_add, add_mul]
  map_smul' c s := by
    apply Subtype.ext
    change C (c • s.val) * X ^ d = c • (C s.val * X ^ d)
    rw [← smul_mul_assoc, smul_C]

variable {I : Type*} [Fintype I] {d D : ℕ}

theorem canonicalTerm_product_val (s : I → canonicalPower E M (d : ℤ)) (u : I → ℕ) :
    (∏ i, canonicalTerm d (s i) ^ u i : canonicalRing E M).val =
      C (∏ i, (s i).val ^ u i) * X ^ (d * ∑ i, u i) := by
  change (canonicalRing E M).val (∏ i, canonicalTerm d (s i) ^ u i) = _
  rw [map_prod]
  simp only [map_pow, Subalgebra.val_apply, canonicalTerm_val, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, pow_mul, map_prod]

theorem exists_canonicalTerm_product (s : I → canonicalPower E M (d : ℤ))
    (u : I → ℕ) (hu : d * ∑ i, u i = D) :
    ∃ t : canonicalPower E M (D : ℤ),
      t.val = ∏ i, (s i).val ^ u i ∧ canonicalTerm D t = ∏ i, canonicalTerm d (s i) ^ u i := by
  let p := ∏ i, canonicalTerm d (s i) ^ u i
  have hp : p.val = C (∏ i, (s i).val ^ u i) * X ^ D := by
    rw [← hu]
    exact canonicalTerm_product_val s u
  have h := p.property D
  rw [hp, coeff_C_mul_X_pow, ite_eq_left rfl] at h
  exact ⟨⟨_, h⟩, rfl, Subtype.ext hp.symm⟩

/-- Count an independent family of products with equal total degree. -/
theorem card_le_plurigenus_of_products [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M]
    {J : Type*} [Fintype J] (s : I → canonicalPower E M (d : ℤ)) (u : J → I → ℕ)
    (hu : ∀ j, d * ∑ i, u j i = D)
    (hi : LinearIndependent ℂ (fun j ↦ ∏ i, canonicalTerm d (s i) ^ u j i)) :
    Fintype.card J ≤ plurigenus E M D := by
  choose t _ ht using fun j ↦ exists_canonicalTerm_product s (u j) (hu j)
  have hl : LinearIndependent ℂ t := by
    apply LinearIndependent.of_comp (canonicalTermLinear E M D)
    change LinearIndependent ℂ (fun j ↦ canonicalTerm D (t j))
    simpa only [ht] using hi
  have := finiteDimensional_canonicalPower E M (D : ℤ)
  exact hl.fintype_card_le_finrank

end ComplexGeometry
