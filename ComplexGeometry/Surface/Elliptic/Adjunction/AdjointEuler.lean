module

import ComplexGeometry.Surface.Elliptic.Adjunction.SmoothAdjointDimension
import ComplexGeometry.Surface.Divisor.Cohomology.CompactRiemannRoch
import ComplexGeometry.Surface.Divisor.Connected.NumericallyConnectedUnit
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
import ComplexGeometry.Surface.Divisor.Cohomology.CompactDivisorCohomology

/-!
# The adjoint line on a numerically connected divisor of arithmetic genus one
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

theorem finrank_structure_one (hn : D.IsNumericallyConnected d) :
    (finrank ℂ (moduleCohomology (divisorStructureModule s) 1) : ℤ) = arithmeticGenus s := by
  have he : moduleEulerChar (divisorStructureModule s) = moduleIndex01 (divisorStructureModule s) :=
    D.moduleEulerChar_eq d (LineCocycle.trivial E X)
  rw [arithmeticGenus,he,moduleIndex01,hn.finrank_structure D d]
  simp

theorem finrank_adjoint_of_defining {S : Set X} (hs : IsDefiningSection s S)
    (hc : IsConnected S) (hn : D.IsNumericallyConnected d) :
    (finrank ℂ (moduleCohomology (divisorModule s ((canonicalLine E X).tensor L)) 0) : ℤ) =
      arithmeticGenus s := by
  have hk : IsCompact S := by
    rw [← show {x | s.val x = 0} = S from Set.ext hs.zero_iff]
    exact D.compact
  rw [hs.finrank_adjoint d hk hc,D.finrank_structure_one d hn]

theorem subsingleton_cohomology_one (hg : arithmeticGenus s = 1)
    (ha : D.degree d A = 0)
    (hz : finrank ℂ (moduleCohomology (divisorModule s A) 0) = 0) :
    Subsingleton (moduleCohomology (divisorModule s A) 1) := by
  have he := D.riemannRoch d A
  rw [ha,hg,hz] at he
  let := D.finiteDimensional_cohomology d A 1
  have hv : finrank ℂ (moduleCohomology (divisorModule s A) 1) = 0 := by omega
  exact finrank_zero_iff.mp hv

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
