module

public import ComplexGeometry.Surface.Adjunction.RiemannRochSubgroup
import ComplexGeometry.Divisor.Structure.DivisorSum
public import ComplexGeometry.Divisor.Structure.DivisorEuler
import ComplexGeometry.LineBundle.Euler.EulerOperations

/-!
# Adjunction and the addition formula for the arithmetic genus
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

theorem moduleEulerChar_divisorModule_of_mem (hs : Dense {x | s.val x ≠ 0})
    (hd : L.picardClass ∈ PicardGroup.riemannRochSubgroup h) :
    2 * moduleEulerChar (divisorModule s K) =
      2 * K.intersectionNumber h L -
        (canonicalLine E X).intersectionNumber h L - L.intersectionNumber h L := by
  have he := L.riemannRochDifference_sub_homLine h K
  rw [L.riemannRochDifference_homLine h K hd,sub_self] at he
  rw [moduleEulerChar_divisorModule K hs]
  omega

theorem arithmeticGenus_adjunction_of_mem (hs : Dense {x | s.val x ≠ 0})
    (hd : L.picardClass ∈ PicardGroup.riemannRochSubgroup h) :
    2 * arithmeticGenus s - 2 =
      (canonicalLine E X).intersectionNumber h L + L.intersectionNumber h L := by
  have he := moduleEulerChar_divisorModule_of_mem h (trivial E X) hs hd
  have hz : (trivial E X).intersectionNumber h L = 0 := by
    simp [intersectionNumber,(isTrivial_trivial E X).eulerClass_eq_zero]
  rw [hz] at he
  rw [arithmeticGenus,divisorStructureModule]
  omega

theorem moduleEulerChar_divisorModule_eq_intersection_of_mem
    (hs : Dense {x | s.val x ≠ 0}) (hd : L.picardClass ∈ PicardGroup.riemannRochSubgroup h) :
    moduleEulerChar (divisorModule s K) = K.intersectionNumber h L + 1 - arithmeticGenus s := by
  have he := moduleEulerChar_divisorModule_of_mem h K hs hd
  have hD := arithmeticGenus_adjunction_of_mem h hs hd
  omega

variable {K} {t : K.sections}

/-- No disjointness condition, and the class assumption is needed for just
one of the two divisors. -/
theorem arithmeticGenus_add_of_mem (hs : Dense {x | s.val x ≠ 0})
    (ht : Dense {x | t.val x ≠ 0}) (hd : K.picardClass ∈ PicardGroup.riemannRochSubgroup h) :
    arithmeticGenus (L.tensorSections K s t) =
      arithmeticGenus s + arithmeticGenus t + L.intersectionNumber h K - 1 := by
  rw [arithmeticGenus_tensorSections hs ht,
    moduleEulerChar_divisorModule_eq_intersection_of_mem h _ ht hd,
    intersectionNumber_power_left]
  ring

end LineCocycle

end ComplexGeometry
