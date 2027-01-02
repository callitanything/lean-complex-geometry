module

import ComplexGeometry.Surface.Adjunction.ArithmeticAdjunction
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection

/-!
# Surface Riemann–Roch for differences of effective divisors
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

namespace LineCocycle

variable {E X : Type} {ι κ ν : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] (h : finrank ℂ E = 2)
  {L : LineCocycle E X ι} {K : LineCocycle E X κ} {s : L.sections} {t : K.sections}

theorem surfaceRiemannRoch_of_section (hs : Dense {x | s.val x ≠ 0}) :
    2 * (L.holomorphicEulerChar - structureEulerChar E X) =
      L.intersectionNumber h L - (canonicalLine E X).intersectionNumber h L :=
  L.surfaceRiemannRoch_of_mem h (mem_riemannRochSubgroup_of_section h hs)

theorem surfaceRiemannRoch_of_difference (B : LineCocycle E X ν)
    (hs : Dense {x | s.val x ≠ 0}) (ht : Dense {x | t.val x ≠ 0})
    (he : B.picardClass = L.picardClass / K.picardClass) :
    2 * (B.holomorphicEulerChar - structureEulerChar E X) =
      B.intersectionNumber h B - (canonicalLine E X).intersectionNumber h B := by
  apply B.surfaceRiemannRoch_of_mem h
  rw [he]
  exact (PicardGroup.riemannRochSubgroup h).div_mem
    (mem_riemannRochSubgroup_of_section h hs) (mem_riemannRochSubgroup_of_section h ht)

/-- It suffices to clear poles by an effective divisor. -/
theorem surfaceRiemannRoch_of_tensor_section {u : (L.tensor K).sections}
    (ht : Dense {x | t.val x ≠ 0}) (hu : Dense {x | u.val x ≠ 0}) :
    2 * (L.holomorphicEulerChar - structureEulerChar E X) =
      L.intersectionNumber h L - (canonicalLine E X).intersectionNumber h L := by
  refine surfaceRiemannRoch_of_difference h L hu ht ?_
  rw [picardClass_tensor,mul_div_cancel_right]

/-- The Euler characteristic of an arbitrary line bundle twisted by
the negative of an effective divisor. -/
theorem holomorphicEulerChar_sub_divisor (B : LineCocycle E X ν)
    (hs : Dense {x | s.val x ≠ 0}) :
    (L.homLine B).holomorphicEulerChar =
      B.holomorphicEulerChar - B.intersectionNumber h L + arithmeticGenus s - 1 := by
  have he := moduleEulerChar_divisorModule_eq_intersection h B hs
  rw [moduleEulerChar_divisorModule B hs] at he
  omega

end LineCocycle

end ComplexGeometry
