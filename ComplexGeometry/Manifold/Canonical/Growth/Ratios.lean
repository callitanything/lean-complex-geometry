module

import ComplexGeometry.LineBundle.Meromorphic.IndependentRatios
import ComplexGeometry.Manifold.Canonical.Growth.Products
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Meromorphic.HomogeneousProducts
public import ComplexGeometry.LineBundle.Meromorphic.MeromorphicQuotient
public import ComplexGeometry.Manifold.Canonical.Ring.Basic
import ComplexGeometry.Algebra.Polynomial.MonomialTest
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Independent meromorphic ratios of pluricanonical sections
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle Polynomial

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M]

variable {k d : ℕ}

private theorem iterated_power_le (d D : ℕ) :
    (((canonicalLine E M).power d).power D).sections ≤ canonicalPower E M ↑(d * D) := by
  rw [LineCocycle.power_power, canonicalLine_sections, Nat.cast_mul]

theorem independent_canonical_products
    (s : Fin (k + 1) → canonicalPower E M (d : ℤ))
    (hs : AlgebraicIndependent ℂ (fun i ↦ canonicalTerm d (s i))) (D : ℕ) :
    LinearIndependent ℂ (fun u : {u : Fin (k + 1) → ℕ // ∑ i, u i = D} ↦
      homogeneousProduct (L := (canonicalLine E M).power d) s u.val u.property) := by
  let T := (canonicalTermLinear E M (d * D)).comp
    (Submodule.inclusion (iterated_power_le d D))
  apply LinearIndependent.of_comp T
  have hi := algebraicIndependent_iff_independent_products.mp hs
  convert hi.comp (Subtype.val : {u : Fin (k + 1) → ℕ // ∑ i, u i = D} → _) Subtype.val_injective using 1
  funext u
  apply Subtype.ext
  change C (homogeneousProduct (L := (canonicalLine E M).power d) s u.val u.property).val *
    X ^ (d * D) = (∏ i, canonicalTerm d (s i) ^ u.val i : canonicalRing E M).val
  rw [canonicalTerm_product_val, u.property]
  congr 2
  funext x
  simp [homogeneousProduct]

/-- Divide a homogeneous independent system by its first member. -/
theorem independent_canonical_ratios [PreconnectedSpace M]
    (s : Fin (k + 1) → canonicalPower E M (d : ℤ))
    (hs : AlgebraicIndependent ℂ (fun i ↦ canonicalTerm d (s i))) :
    ∃ ht : Dense {x | (s 0).val x ≠ 0}, AlgebraicIndependent ℂ
      (fun i : Fin k ↦ meromorphicQuotient (L := (canonicalLine E M).power d)
        (s i.succ) (s 0) ht) := by
  have hn : s 0 ≠ 0 := by
    intro hz
    apply hs.linearIndependent.ne_zero 0
    change canonicalTermLinear E M d (s 0) = 0
    rw [hz, map_zero]
  have ht := ((canonicalLine E M).power d).dense_nonzero (s := s 0) hn
  exact ⟨ht, algebraicIndependent_of_homogeneousProducts
    (L := (canonicalLine E M).power d) (k := k) s ht (independent_canonical_products s hs)⟩

end ComplexGeometry
