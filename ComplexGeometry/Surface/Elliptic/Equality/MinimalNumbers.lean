module

public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Surface.Elliptic.Canonical.Square
import ComplexGeometry.Surface.Elliptic.Discriminant.EulerBound
import ComplexGeometry.Surface.Elliptic.Equality.TopologicalEuler

/-!
# Characteristic numbers of a minimal surface admitting an elliptic fibration
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module TauCeti

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

theorem IsEllipticSurface.structureEulerChar_nonneg (h : IsEllipticSurface E X)
    (hm : IsMinimalSurface E X) : 0 ≤ structureEulerChar E X := by
  obtain ⟨B,_,_,_,_,_,_,_,p,f⟩ := h.2
  exact f.structureEulerChar_nonneg (hm.isRelativelyMinimal p)

theorem IsEllipticSurface.eulerChar_eq_zero_of_structureEulerChar_eq_zero
    (h : IsEllipticSurface E X) (hm : IsMinimalSurface E X) (hχ : structureEulerChar E X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 := by
  obtain ⟨B,_,_,_,_,_,_,_,p,f⟩ := h.2
  exact f.eulerChar_eq_zero_of_structureEulerChar_eq_zero (hm.isRelativelyMinimal p) hχ

theorem IsEllipticSurface.canonicalSquare_eq_zero
    (h : IsEllipticSurface E X) (hm : IsMinimalSurface E X) :
    canonicalSquare X h.1.dimension = 0 := by
  obtain ⟨B,_,_,_,_,_,_,_,p,f⟩ := h.2
  exact f.canonicalSquare_eq_zero (hm.isRelativelyMinimal p)

end ComplexGeometry
