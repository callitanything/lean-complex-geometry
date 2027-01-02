module

public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Tensor.Iso
public import ComplexGeometry.Fibration.Adjunction.FiberJacobian
public import ComplexGeometry.Manifold.Canonical.Section.PowerOperations

/-!
# Adjunction along a smooth fiber

Trivialize the canonical line of the base at the image point using its
preferred chart. This yields an actual isomorphism on the fiber, and a
restriction map for sections of every integral power.
-/

@[expose] public noncomputable section

open Function Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {F D E : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

variable {X M B : Type*}
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℂ, F) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]

variable (e : E ≃ₗ[ℂ] F × D)
variable {i : X → M} {p : M → B} {b : B}
  (hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ i)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  (hc : ∀ x, p (i x) = b)
  (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E) i x))
  (hsur : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p (i x)))

include hp hc hinj hsur in
private theorem fiberAdjunction_coeff_formula {a x : X}
    (ha : x ∈ (chartAt F a).source) (hm : i x ∈ (chartAt E (i a)).source) :
    (((canonicalLine E M).pullback hi).homLine (canonicalLine F X)).coeff
      (fiberJacobian e i p) (i a, a) x = chartFiberJacobian e i p a x := by
  rw [LineCocycle.homLine_coeff]
  change (transition F x a x * fiberJacobian e i p x) /
    transition E (i x) (i a) (i x) = chartFiberJacobian e i p a x
  exact (chartFiberJacobian_eq e hi hp hc hinj hsur ha hm).symm

/-- Adjunction with the fiber block first and the base block last. -/
def fiberAdjunction
    (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
    (hc : ∀ x, p (i x) = b)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E) i x))
    (hsur : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p (i x))) :
    ((canonicalLine E M).pullback hi).Iso (canonicalLine F X) where
  hom := ⟨fiberJacobian e i p, by
    apply (((canonicalLine E M).pullback hi).homLine (canonicalLine F X)).mem_sections_iff_at_index.mpr
    intro x
    have h := contMDiffAt_chartFiberJacobian e hi hp hc hinj hsur x
    apply h.congr_of_eventuallyEq
    filter_upwards [(chartAt F x).open_source.mem_nhds (mem_chart_source F x),
      hi.continuous.continuousAt.preimage_mem_nhds
        ((chartAt E (i x)).open_source.mem_nhds (mem_chart_source E (i x)))] with y hy hiy
    exact fiberAdjunction_coeff_formula e hi hp hc hinj hsur hy hiy
  ⟩
  ne_zero := by
    intro x
    exact fiberJacobian_ne_zero e hi hp hc hinj hsur x

@[simp]
theorem fiberAdjunction_hom_apply (x : X) :
    (fiberAdjunction e hi hp hc hinj hsur).hom.val x = fiberJacobian e i p x := by
  rfl

theorem fiberAdjunction_coeff {a x : X}
    (ha : x ∈ (chartAt F a).source) (hm : i x ∈ (chartAt E (i a)).source) :
    (((canonicalLine E M).pullback hi).homLine (canonicalLine F X)).coeff
      (fiberAdjunction e hi hp hc hinj hsur).hom.val (i a, a) x = chartFiberJacobian e i p a x := by
  exact fiberAdjunction_coeff_formula e hi hp hc hinj hsur ha hm

/-- Use adjunction for powers of either sign. -/
def fiberAdjunctionPower (m : ℤ) :
    (((canonicalLine E M).power m).pullback hi).Iso ((canonicalLine F X).power m) :=
  (fiberAdjunction e hi hp hc hinj hsur).power m

/-- Pull a pluricanonical section back along the fiber by adjunction. -/
def restrictToFiber (m : ℤ) : canonicalPower E M m →ₗ[ℂ] canonicalPower F X m :=
  (fiberAdjunctionPower e hi hp hc hinj hsur m).sectionsEquivComplex.toLinearMap.comp
    (((canonicalLine E M).power m).pullbackSections hi)

theorem restrictToFiber_apply (m : ℤ) (s : canonicalPower E M m) (x : X) :
    (restrictToFiber e hi hp hc hinj hsur m s).val x =
      fiberJacobian e i p x ^ m * s.val (i x) := by
  rfl

theorem restrictToFiber_ne_zero_iff (m : ℤ) (s : canonicalPower E M m) (x : X) :
    (restrictToFiber e hi hp hc hinj hsur m s).val x ≠ 0 ↔ s.val (i x) ≠ 0 := by
  rw [restrictToFiber_apply]
  exact (mul_ne_zero_iff).trans (and_iff_right (zpow_ne_zero m (fiberJacobian_ne_zero e hi hp hc hinj hsur x)))

theorem restrictToFiber_mul (m n : ℤ) (s : canonicalPower E M m) (t : canonicalPower E M n) :
    (restrictToFiber e hi hp hc hinj hsur (m + n)
      ⟨s.val * t.val, mul_mem_canonicalPower s.property t.property⟩).val =
        (restrictToFiber e hi hp hc hinj hsur m s).val *
        (restrictToFiber e hi hp hc hinj hsur n t).val := by
  funext x
  simp only [Pi.mul_apply, restrictToFiber_apply]
  rw [zpow_add₀ (fiberJacobian_ne_zero e hi hp hc hinj hsur x)]
  ring

end ComplexGeometry
