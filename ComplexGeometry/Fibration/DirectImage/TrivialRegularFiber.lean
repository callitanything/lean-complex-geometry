module

public import ComplexGeometry.Fibration.DirectImage.Frame.RegularFiberDimension
import ComplexGeometry.LineBundle.Section.Compact
import ComplexGeometry.LineBundle.Picard.Order
public import ComplexGeometry.LineBundle.Section.Trivial
import ComplexGeometry.LineBundle.Tensor.Local

/-!
# Triviality on a single regular fiber

The canonical order gives a test for every signed power. The
dimension statement also needs a nonempty connected compact fiber.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E F ι : Type*} {M B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)

/-- Triviality of the restricted line for the intrinsic atlas of a regular fiber. -/
def IsTrivialOnRegularFiber (L : LineCocycle E M ι) (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) : Prop :=
  let C := regularFiberAtlas e hp b hd
  letI := C.chartedSpace
  letI := C.isManifold
  (L.pullback C.contMDiff_val).IsTrivial

variable {L : LineCocycle E M ι} {b : B} {hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)}

theorem IsTrivialOnRegularFiber.dimension_eq_one (h : L.IsTrivialOnRegularFiber e hp b hd)
    (hc : IsCompact (p ⁻¹' {b})) (hconn : IsConnected (p ⁻¹' {b})) :
    regularFiberSectionDimension hp L b hd = 1 := by
  let A := regularFiberAtlas e hp b hd
  let := A.chartedSpace
  let := A.isManifold
  let : CompactSpace ↥(p ⁻¹' {b}) := isCompact_iff_compactSpace.mp hc
  let : ConnectedSpace ↥(p ⁻¹' {b}) := isConnected_iff_connectedSpace.mp hconn
  rw [regularFiberSectionDimension_eq_finrank, regularFiberSections_eq hp L b hd A]
  exact h.finrank_eq_one

theorem isTrivialOnRegularFiber_canonical_iff (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) :
    (canonicalLine E M).IsTrivialOnRegularFiber e hp b hd ↔
      (regularFiberAtlas e hp b hd).order = 1 := by
  let A := regularFiberAtlas e hp b hd
  let := A.chartedSpace
  let := A.isManifold
  change ((canonicalLine E M).pullback A.contMDiff_val).IsTrivial ↔
    canonicalOrder F ↥(p ⁻¹' {b}) = 1
  rw [(regularFiberAdjunction e hp b hd).isTrivial_iff,
    (canonicalLine F ↥(p ⁻¹' {b})).isTrivial_iff_orderOf_eq_one,
    orderOf_canonicalLine]

theorem isTrivialOnRegularFiber_canonicalPower_iff (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) (m : ℤ) :
    ((canonicalLine E M).power m).IsTrivialOnRegularFiber e hp b hd ↔
      ((regularFiberAtlas e hp b hd).order : ℤ) ∣ m := by
  let A := regularFiberAtlas e hp b hd
  let := A.chartedSpace
  let := A.isManifold
  change (((canonicalLine E M).power m).pullback A.contMDiff_val).IsTrivial ↔
    (canonicalOrder F ↥(p ⁻¹' {b}) : ℤ) ∣ m
  rw [pullback_power, ((regularFiberAdjunction e hp b hd).power m).isTrivial_iff,
    (canonicalLine F ↥(p ⁻¹' {b})).isTrivial_power_iff, orderOf_canonicalLine]

end ComplexGeometry.LineCocycle
