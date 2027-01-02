module

import ComplexGeometry.Surface.Resolution.DivisorResolution
import ComplexGeometry.Surface.Adjunction.MultipleDivisorGenus
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Surface.Adjunction.RiemannRochSubgroup
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Adjunction.DivisorRiemannRoch
import ComplexGeometry.LineBundle.Twist.Basic

/-!
# Arithmetic adjunction for arbitrary effective divisors on compact surfaces
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

namespace LineCocycle

variable {E X : Type} {ι κ ν : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] (h : finrank ℂ E = 2)
  {L : LineCocycle E X ι} {K : LineCocycle E X κ} {s : L.sections} {t : K.sections}

/-- Resolution, descent through the exceptional divisors and the
curve formula show translation invariance for every effective class. -/
theorem mem_riemannRochSubgroup_of_section (hs : Dense {x | s.val x ≠ 0}) :
    L.picardClass ∈ PicardGroup.riemannRochSubgroup h :=
  (hasSmoothStrictTransform h hs).mem_riemannRochSubgroup h hs

/-- Arithmetic adjunction including singular and nonreduced divisors. -/
theorem arithmeticGenus_adjunction (hs : Dense {x | s.val x ≠ 0}) :
    2 * arithmeticGenus s - 2 =
      (canonicalLine E X).intersectionNumber h L + L.intersectionNumber h L :=
  arithmeticGenus_adjunction_of_mem h hs (mem_riemannRochSubgroup_of_section h hs)

theorem arithmeticGenus_adjunction_of_ne_zero [PreconnectedSpace X] (hs : s ≠ 0) :
    2 * arithmeticGenus s - 2 =
      (canonicalLine E X).intersectionNumber h L + L.intersectionNumber h L :=
  arithmeticGenus_adjunction h (dense_nonzero hs)

/-- Riemann–Roch on the effective divisor, with the restriction of
an arbitrary holomorphic line bundle on the surface. -/
theorem moduleEulerChar_divisorModule_eq_intersection (B : LineCocycle E X ν)
    (hs : Dense {x | s.val x ≠ 0}) :
    moduleEulerChar (divisorModule s B) = B.intersectionNumber h L + 1 - arithmeticGenus s :=
  moduleEulerChar_divisorModule_eq_intersection_of_mem h B hs
    (mem_riemannRochSubgroup_of_section h hs)

/-- No assumption on the components common to the two divisors. -/
theorem arithmeticGenus_add (hs : Dense {x | s.val x ≠ 0}) (ht : Dense {x | t.val x ≠ 0}) :
    arithmeticGenus (L.tensorSections K s t) =
      arithmeticGenus s + arithmeticGenus t + L.intersectionNumber h K - 1 :=
  arithmeticGenus_add_of_mem h hs ht (mem_riemannRochSubgroup_of_section h ht)

/-- The arithmetic genus of a multiple effective divisor, including multiplicities. -/
theorem arithmeticGenus_multiple (hs : Dense {x | s.val x ≠ 0}) (n : ℕ) :
    2 * arithmeticGenus (L.powSection s n) =
      2 + n * (2 * arithmeticGenus s - 2) +
        n * ((n : ℤ) - 1) * L.intersectionNumber h L :=
  arithmeticGenus_powSection h hs (mem_riemannRochSubgroup_of_section h hs) n

include h in
theorem arithmeticGenus_eq_of_eulerClass_eq
    (hs : Dense {x | s.val x ≠ 0}) (ht : Dense {x | t.val x ≠ 0})
    (he : L.eulerClass = K.eulerClass) : arithmeticGenus s = arithmeticGenus t := by
  have h₁ := arithmeticGenus_adjunction h hs
  have h₂ := arithmeticGenus_adjunction h ht
  simp only [intersectionNumber,he] at h₁ h₂
  omega

end LineCocycle

end ComplexGeometry
