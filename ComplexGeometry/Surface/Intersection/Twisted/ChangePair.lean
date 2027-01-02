module

public import ComplexGeometry.Surface.Intersection.Twisted.Area
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.LineBundle.Canonical.JacobianModels
import ComplexGeometry.Surface.Intersection.Pairing.FiniteDegree
import ComplexGeometry.LineBundle.Picard.Pullback
import ComplexGeometry.LineBundle.Twist.Basic

/-!
# The complementary intersection number under biholomorphisms
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

variable {X ι : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (L : LineCocycle E X ι)
open Bundle TopologicalSpace

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
   (e : E ≃L[ℂ] F)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]

theorem pullback_pair (d : finrank ℂ E = 2) (h : finrank ℂ F = 2)
    (φ : Y ≃ₘ⟮𝓘(ℂ,F),𝓘(ℂ,E)⟯ X) :
    (L.pullback φ.contMDiff).intersectionNumber h (otherLine (L.pullback φ.contMDiff)) =
      L.intersectionNumber d (otherLine L) := by
  let l : E ≃ₗ[ℂ] F := LinearEquiv.ofFinrankEq _ _ (d.trans h.symm)
  have hi := jacobianIsoOfEquiv l φ.isLocalDiffeomorph
  simp only [otherLine,LineCocycle.intersectionNumber_homLine_right,
    LineCocycle.intersectionNumber_power_right]
  rw [← hi.intersectionNumber_right,
    LineCocycle.intersectionNumber_pullback_diffeomorph h d φ L (canonicalLine E X),
    LineCocycle.intersectionNumber_pullback_diffeomorph h d φ L L]

end ComplexGeometry.SurfaceIndex
