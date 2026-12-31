module

public import TauCeti.Geometry.Manifold.Complex.Integration

/-!
# The complex orientation of a curve, for two real coordinates
-/

@[expose] public noncomputable section

open IsManifold
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace ComplexGeometry.CurveOrientation

open TauCeti

variable (B : Type) [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]

/-- The complex orientation of a curve, indexed by `Fin 2`. At each point it is the orientation
of the basis `1, i`, by `orientationAt_realOrientation`. -/
def realOrientation : Manifold.Orientation 𝓘(ℝ,ℂ) B (Fin 2) :=
  have : IsManifold 𝓘(ℂ) 1 B := .of_le (n := ∞) (by simp)
  (complexManifoldOrientation ℂ B).reindex
    (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))

variable {B}

theorem orientationAt_realOrientation (x : B) :
    (realOrientation B).orientationAt x = Complex.orientation := by
  have : IsManifold 𝓘(ℂ) 1 B := .of_le (n := ∞) (by simp)
  rw [realOrientation, Manifold.Orientation.orientationAt_reindex,
    orientationAt_complexManifoldOrientation_eq_complexOrientation,
    ← reindex_complexOrientation_complex]
  rfl

end ComplexGeometry.CurveOrientation
