module

import ComplexGeometry.Surface.Divisor.Cohomology.CompactRiemannRoch
import ComplexGeometry.Divisor.Restriction.DivisorThickening
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisorDegree
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Sheaf.Coherent.CompactCohomologyBounds
import ComplexGeometry.Surface.Divisor.Cohomology.CompactDivisorCohomology
import ComplexGeometry.Surface.Divisor.Cohomology.CompactEulerStep
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeOperations
import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness

/-!
# Euler characteristic of a multiple of a compact divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

universe u

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {ι : Type u} {κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections} {f : K.Hom L}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  (D : IsCompactDivisor s) (d : finrank ℂ E = 2) (A : LineCocycle E X ν)

namespace LineCocycle

namespace IsCompactDivisor

include D d

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] d in
theorem powSection (n : ℕ) : IsCompactDivisor (L.powSection s n) := by
  refine ⟨D.dense.mono (fun _ hx ↦ pow_ne_zero _ hx),
    D.compact.of_isClosed_subset (isClosed_equal _ 0) ?_⟩
  exact fun _ hx ↦ of_not_not fun he ↦ pow_ne_zero n he hx

theorem moduleEulerChar_succ (r : ℕ) :
    moduleEulerChar (divisorModule (L.powSection s (r+1)) A) =
      moduleEulerChar (divisorModule (L.powSection s r) A) +
      moduleEulerChar (divisorModule s A) - (r : ℤ) * D.degree d L := by
  have he := moduleEulerChar_add_of_cohomology_bounds
    (shortExact_divisorThickeningSequence s A r D.dense)
    (D.cohomology d ((L.power r).homLine A))
    ((D.powSection r).cohomology d A)
  change moduleEulerChar (divisorModule (L.powSection s (r+1)) A) =
    moduleEulerChar (divisorModule s ((L.power r).homLine A)) +
    moduleEulerChar (divisorModule (L.powSection s r) A) at he
  have ht := D.moduleEulerChar_sub d ((L.power r).homLine A) A
  rw [D.degree_homLine,D.degree_power] at ht
  omega

theorem moduleEulerChar_multiple (r : ℕ) :
    2 * moduleEulerChar (divisorModule (L.powSection s r) A) =
      (r : ℤ) * (2 * moduleEulerChar (divisorModule s A) - (r - 1 : ℤ) * D.degree d L) := by
  induction r with
  | zero =>
    rw [(D.powSection 0).moduleEulerChar_of_empty d A
      (fun x ↦ by rw [powSection_apply,pow_zero]; exact one_ne_zero)]
    simp
  | succ r ih =>
    rw [D.moduleEulerChar_succ d A r,Nat.cast_succ]
    linear_combination ih

theorem moduleEulerChar_multiple_of_square_zero (h : D.degree d L = 0) (r : ℕ) :
    moduleEulerChar (divisorModule (L.powSection s r) A) =
      (r : ℤ) * moduleEulerChar (divisorModule s A) := by
  have he := D.moduleEulerChar_multiple d A r
  rw [h,mul_zero,sub_zero,← mul_assoc,mul_comm (r : ℤ) 2,mul_assoc] at he
  omega

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
