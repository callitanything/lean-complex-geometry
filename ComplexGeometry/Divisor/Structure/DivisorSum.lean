module

public import ComplexGeometry.Divisor.Structure.DivisorEuler
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Euler characteristics for sums of effective divisors
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

section DenseNonzero

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {s : L.sections} {t : K.sections}

/-- The tensor product of sections with dense nonzero loci has dense nonzero locus. -/
theorem dense_nonzero_tensorSections (hs : Dense {x | s.val x ≠ 0})
    (ht : Dense {x | t.val x ≠ 0}) :
    Dense {x | (L.tensorSections K s t).val x ≠ 0} := by
  refine (hs.inter_of_isOpen_left ht (L.isOpen_nonzero s)).mono ?_
  intro x hx
  rw [mem_ofPred_eq, tensorSections_apply]
  exact mul_ne_zero hx.1 hx.2

end DenseNonzero

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {s : L.sections} {t : K.sections}

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [CompactSpace M]

theorem moduleEulerChar_divisorModule_tensorSections {τ : Type*} (N : LineCocycle E M τ)
    (hs : Dense {x | s.val x ≠ 0}) (ht : Dense {x | t.val x ≠ 0}) :
    moduleEulerChar (divisorModule (L.tensorSections K s t) N) =
      moduleEulerChar (divisorModule s N) + moduleEulerChar (divisorModule t (L.homLine N)) := by
  have h : ((L.tensor K).homLine N).holomorphicEulerChar =
      (K.homLine (L.homLine N)).holomorphicEulerChar := by
    apply holomorphicEulerChar_eq_of_picardClass
    simp only [homLine, picardClass_tensor, picardClass_dual]
    group
  rw [moduleEulerChar_divisorModule N (dense_nonzero_tensorSections hs ht),
    moduleEulerChar_divisorModule N hs, moduleEulerChar_divisorModule _ ht, h]
  ring

theorem arithmeticGenus_tensorSections (hs : Dense {x | s.val x ≠ 0})
    (ht : Dense {x | t.val x ≠ 0}) :
    arithmeticGenus (L.tensorSections K s t) =
      arithmeticGenus s - moduleEulerChar (divisorModule t (L.power (-1))) := by
  rw [arithmeticGenus, divisorStructureModule, moduleEulerChar_divisorModule_tensorSections _ hs ht,
    arithmeticGenus, divisorStructureModule, moduleEulerChar_divisorModule _ ht,
    moduleEulerChar_divisorModule _ ht]
  have h : (K.homLine (L.homLine (trivial E M))).holomorphicEulerChar =
      (K.homLine (L.power (-1))).holomorphicEulerChar := by
    apply holomorphicEulerChar_eq_of_picardClass
    simp only [homLine, picardClass_tensor, picardClass_trivial, mul_one]
  rw [h, homLine, (L.power (-1)).tensorTrivial.holomorphicEulerChar_eq]
  ring

end LineCocycle

end ComplexGeometry
