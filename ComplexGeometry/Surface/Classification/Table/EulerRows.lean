module

import ComplexGeometry.Surface.EllipticBundle.Euler
import ComplexGeometry.Surface.TorusCover.Euler
public import ComplexGeometry.Surface.Classification.Table.Membership
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Surface.Classification.Table.EulerCharacteristic
import ComplexGeometry.Surface.MinimalModel.Invariants

/-!
# Euler numbers in the torus, bi-elliptic and Kodaira rows
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.MinimalModel

open TauCeti Module

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X)

/-- Three types of minimal models whose topological Euler characteristic
vanishes, including both kinds of Kodaira surfaces. -/
theorem eulerChar_zero_of_bundle_classes
    (h : M.HasClass .torus ∨ M.HasClass .bielliptic ∨ M.HasClass .kodaira) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
    eulerChar M.Space = 0 := by
  rcases h with ht | hb | hk
  · exact (show IsComplexTorus E M.Space from ht).eulerChar_eq_zero M.finrank
  · exact (show IsBiellipticSurface E M.Space from hb).eulerChar_eq_zero
  · exact (show IsKodairaSurface E M.Space from hk).eulerChar_eq_zero

theorem eulerChar_eq_steps_of_bundle_classes
    (h : M.HasClass .torus ∨ M.HasClass .bielliptic ∨ M.HasClass .kodaira) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = M.steps := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
  change eulerChar X = M.steps
  rw [← topologicalEulerChar_eq_eulerChar X, M.eulerChar_eq,
    topologicalEulerChar_eq_eulerChar M.Space, M.eulerChar_zero_of_bundle_classes h,zero_add]

end ComplexGeometry.MinimalModel
