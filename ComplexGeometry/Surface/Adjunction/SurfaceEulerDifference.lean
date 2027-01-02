module

public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
import ComplexGeometry.LineBundle.Euler.EulerOperations
import ComplexGeometry.Divisor.Structure.DivisorEuler
import ComplexGeometry.LineBundle.Twist.Basic

/-!
# The difference between the two sides of the surface Riemann–Roch formula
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

/-- Twice the difference, to keep the calculations integral. -/
def riemannRochDifference : ℤ :=
  2 * (L.holomorphicEulerChar - structureEulerChar E X) -
    (L.intersectionNumber h L - (canonicalLine E X).intersectionNumber h L)

theorem riemannRochDifference_trivial :
    (trivial E X).riemannRochDifference h = 0 := by
  simp [riemannRochDifference,structureEulerChar,intersectionNumber,
    (isTrivial_trivial E X).eulerClass_eq_zero]

theorem Iso.riemannRochDifference_eq {L : LineCocycle E X ι} {K : LineCocycle E X κ}
    (u : L.Iso K) : L.riemannRochDifference h = K.riemannRochDifference h := by
  simp only [riemannRochDifference, u.holomorphicEulerChar_eq, intersectionNumber, u.eulerClass_eq]

theorem riemannRochDifference_sub_homLine :
    K.riemannRochDifference h - (L.homLine K).riemannRochDifference h =
      2 * (K.holomorphicEulerChar - (L.homLine K).holomorphicEulerChar) -
        2 * K.intersectionNumber h L +
        (canonicalLine E X).intersectionNumber h L + L.intersectionNumber h L := by
  simp only [riemannRochDifference, intersectionNumber_homLine_left,
    intersectionNumber_homLine_right, intersectionNumber_comm h L K]
  ring

end LineCocycle

namespace PicardGroup

def riemannRochDifference (a : PicardGroup E X) : ℤ :=
  Quotient.liftOn (s := isoSetoid E X) a (fun D ↦ D.riemannRochDifference h)
    (fun _ _ hu ↦ hu.some.riemannRochDifference_eq h)

@[simp] theorem riemannRochDifference_picardClass :
    riemannRochDifference h L.picardClass = L.riemannRochDifference h :=
  L.centeredIso.riemannRochDifference_eq h

@[simp] theorem riemannRochDifference_one :
    riemannRochDifference h (1 : PicardGroup E X) = 0 := by
  rw [← picardClass_trivial,riemannRochDifference_picardClass,riemannRochDifference_trivial]

end PicardGroup

end ComplexGeometry
