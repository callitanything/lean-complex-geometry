module

import ComplexGeometry.Surface.Ruled.Numerical.SecondBetti
import ComplexGeometry.Surface.Ruled.Numerical.CanonicalSquare
import ComplexGeometry.Surface.Ruled.BaseBetti
import ComplexGeometry.Fibration.SurfaceFiber.SurfaceBetti
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Surface.Classification.Table.Negative
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Curve.Topology.CurveBetti
import ComplexGeometry.Surface.Ruled.Numerical.StructureEuler

/-!
# The Betti numbers and characteristic numbers of a ruling over a curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module TauCeti

open scoped ENat TauCeti.ComplexManifold RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B] {p : X → B}

theorem IsHolomorphicFiberBundle.eulerChar_of_sphere
    (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) (d : finrank ℂ E = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 4 * (1 - (curveGenus B : ℤ)) := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  change eulerChar X = _
  rw [← topologicalEulerChar_eq_eulerChar X, surface_eulerChar d,
    h.secondBettiNumber_eq_two_of_sphere d,h.firstBettiNumber_eq_of_sphere,
    firstBettiNumber_eq_two_mul_curveGenus,ENat.toNat_natCast]
  norm_num
  omega

variable {g : ℕ}

theorem IsRuledSurface.secondBettiNumber_eq_two (h : IsRuledSurface E X g) :
    bettiNumber X 2 = 2 := by
  obtain ⟨hX,B,_,_,_,_,_,_,_,p,_,hp⟩ := h
  exact hp.secondBettiNumber_eq_two_of_sphere hX.dimension

/-- This includes a ruling over a rational base. The given projection
can exhibit a nonminimal surface as a sphere bundle. -/
theorem IsRuledSurface.characteristic_numbers (h : IsRuledSurface E X g) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    structureEulerChar E X = 1 - (g : ℤ) ∧
      canonicalSquare X h.1.dimension = 8 * (1 - (g : ℤ)) ∧
      eulerChar X = 4 * (1 - (g : ℤ)) := by
  obtain ⟨hX,B,_,_,_,_,_,_,_,p,rfl,hp⟩ := h
  exact ⟨hp.structureEulerChar_of_sphere hX.dimension,
    hp.canonicalSquare_of_sphere hX.dimension,hp.eulerChar_of_sphere hX.dimension⟩

end ComplexGeometry
