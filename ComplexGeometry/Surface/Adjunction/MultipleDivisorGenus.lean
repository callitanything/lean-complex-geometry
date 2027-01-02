module

import ComplexGeometry.Surface.Adjunction.DivisorRiemannRoch
import ComplexGeometry.LineBundle.Picard.Order
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Surface.Adjunction.RiemannRochSubgroup

/-!
# Arithmetic genera of nonreduced multiples of a divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} {ι κ τ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] (h : finrank ℂ E = 2)
  (L : LineCocycle E X ι) (K : LineCocycle E X κ)

namespace LineCocycle

variable {L} {s : L.sections}

omit [FiniteDimensional ℂ E] [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] in
theorem dense_nonzero_powSection (hs : Dense {x | s.val x ≠ 0}) (n : ℕ) :
    Dense {x | (L.powSection s n).val x ≠ 0} := by
  exact hs.mono fun x hx ↦ pow_ne_zero n hx

theorem arithmeticGenus_powSection (hs : Dense {x | s.val x ≠ 0})
    (hd : L.picardClass ∈ PicardGroup.riemannRochSubgroup h) (n : ℕ) :
    2 * arithmeticGenus (L.powSection s n) =
      2 + n * (2 * arithmeticGenus s - 2) +
        n * ((n : ℤ) - 1) * L.intersectionNumber h L := by
  have hd' : (L.power n).picardClass ∈ PicardGroup.riemannRochSubgroup h := by
    rw [picardClass_power]
    exact Subgroup.zpow_mem _ hd _
  have he := arithmeticGenus_adjunction_of_mem h (dense_nonzero_powSection hs n) hd'
  rw [intersectionNumber_power_left, intersectionNumber_power_right,
    intersectionNumber_power_right] at he
  rw [arithmeticGenus_adjunction_of_mem h hs hd]
  linear_combination he

theorem moduleEulerChar_divisorModule_powSection (hs : Dense {x | s.val x ≠ 0})
    (hd : L.picardClass ∈ PicardGroup.riemannRochSubgroup h) (n : ℕ) :
    2 * moduleEulerChar (divisorModule (L.powSection s n) K) =
      n * (2 * moduleEulerChar (divisorModule s K)) -
        n * ((n : ℤ) - 1) * L.intersectionNumber h L := by
  have hd' : (L.power n).picardClass ∈ PicardGroup.riemannRochSubgroup h := by
    rw [picardClass_power]
    exact Subgroup.zpow_mem _ hd _
  rw [moduleEulerChar_divisorModule_of_mem h K (dense_nonzero_powSection hs n) hd',
    moduleEulerChar_divisorModule_of_mem h K hs hd, intersectionNumber_power_left,
    intersectionNumber_power_right, intersectionNumber_power_right, intersectionNumber_power_right]
  ring

end LineCocycle

end ComplexGeometry
