module

import ComplexGeometry.Surface.Intersection.Length.IntersectionSequence
import ComplexGeometry.Sheaf.Support.FiniteSupport
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Surface.Intersection.Local.IntersectionStalk
import ComplexGeometry.Divisor.Structure.DivisorEuler
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Sheaf.Cohomology.Euler.EulerExact

/-!
# Local lengths and the Euler characteristics of restricted lines
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite Module

namespace LineCocycle

variable {E ι κ ν : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  (s : L.sections) (t : K.sections) (A : LineCocycle E M ν) (x : M)

variable {s t} [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M]
  [CompactSpace M] (hf : (commonZeros s t).Finite)
include hf

theorem finiteDimensional_intersectionAlgebra :
    FiniteDimensional ℂ (IntersectionAlgebra s t x) := by
  let B := trivial E M
  have hd := hasDiscreteStalkSupport_of_finite hf (fun y hy ↦ subsingleton_intersectionStalk s t B y hy)
  have := (isCoherent_intersectionModule s t B).finiteDimensional_cohomology 0
  have := hd.finiteDimensional_moduleStalk x
  exact Module.Finite.of_surjective _ (intersectionStalkEquiv s t B x).surjective

theorem support_localIntersection : Function.support (localIntersection s t) = commonZeros s t := by
  ext y
  have := finiteDimensional_intersectionAlgebra y hf
  exact Nat.pos_iff_ne_zero.symm.trans (localIntersection_pos_iff s t y)

theorem moduleEulerChar_intersectionModule :
    moduleEulerChar (intersectionModule s t A) = ∑ᶠ y : M, (localIntersection s t y : ℤ) := by
  have := (isCoherent_intersectionModule s t A).finiteDimensional_cohomology 0
  rw [moduleEulerChar_eq_sum_stalk hf (fun y hy ↦ subsingleton_intersectionStalk s t A y hy)]
  simp only [finrank_intersectionStalk]

theorem moduleEulerChar_sub_eq_sum_localIntersection (d : 2 ≤ finrank ℂ E) :
    moduleEulerChar (divisorModule s A) - moduleEulerChar (divisorModule s (K.homLine A)) =
      ∑ᶠ y : M, (localIntersection s t y : ℤ) := by
  have hs := shortExact_intersectionSequence A d (fun y ↦ isolatedCommonZeroAt_of_finite y hf)
  have h := moduleEulerChar_add_of_shortExact (S := intersectionSequence s t A) hs
    (isCoherent_divisorModule s (K.homLine A)) (isCoherent_divisorModule s A)
    (isCoherent_intersectionModule s t A)
  change moduleEulerChar (divisorModule s A) =
    moduleEulerChar (divisorModule s (K.homLine A)) + moduleEulerChar (intersectionModule s t A) at h
  rw [h,moduleEulerChar_intersectionModule A hf,add_sub_cancel_left]

theorem sum_localIntersection_eq_euler (d : 2 ≤ finrank ℂ E) (hs : Dense {x | s.val x ≠ 0}) :
    (∑ᶠ y : M, (localIntersection s t y : ℤ)) =
      A.holomorphicEulerChar - (L.homLine A).holomorphicEulerChar -
        (K.homLine A).holomorphicEulerChar + (L.homLine (K.homLine A)).holomorphicEulerChar := by
  rw [← moduleEulerChar_sub_eq_sum_localIntersection A hf d,moduleEulerChar_divisorModule A hs,
    moduleEulerChar_divisorModule (K.homLine A) hs]
  ring

end LineCocycle

end ComplexGeometry
