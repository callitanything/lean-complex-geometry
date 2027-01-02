module

public import ComplexGeometry.Curve.Divisor.ZeroDivisor
public import ComplexGeometry.Divisor.Structure.DivisorSum

/-!
# Zero divisors of products

The zero divisor of a product of sections with dense nonzero loci is the sum
of their zero divisors. No connectedness or compactness is required.
-/

public section
open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology
namespace ComplexGeometry.LineCocycle

variable {B ι κ : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {L : LineCocycle ℂ B ι} {K : LineCocycle ℂ B κ}
  {s : L.sections} {t : K.sections}

/-- The zero divisor of a tensor product is the sum of the zero divisors. -/
theorem zeroDivisorOfDense_tensorSections (hs : Dense {x | s.val x ≠ 0})
    (ht : Dense {x | t.val x ≠ 0}) :
    (L.tensor K).zeroDivisorOfDense (L.tensorSections K s t)
        (dense_nonzero_tensorSections hs ht) = L.zeroDivisorOfDense s hs + K.zeroDivisorOfDense t ht := by
  ext b
  rw [zeroDivisorOfDense_apply, L.vanishingOrder_tensorSections,
    ENat.toNat_add (L.vanishingOrder_ne_top_of_dense hs b) (K.vanishingOrder_ne_top_of_dense ht b)]
  simp [zeroDivisorOfDense_apply]

end ComplexGeometry.LineCocycle
