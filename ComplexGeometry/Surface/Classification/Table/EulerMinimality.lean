module

public import ComplexGeometry.Surface.Classification.Table.Membership
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Surface.Classification.Table.EulerBetti
import ComplexGeometry.Surface.Classification.Table.ZeroEulerRecognition
import ComplexGeometry.Surface.MinimalModel.Invariants
import ComplexGeometry.Surface.MinimalModel.Torsion

/-!
# Euler vanishing detects minimality in Kodaira dimension zero with positive first Betti number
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
  (M : MinimalModel E X) {c : SurfaceClass}

theorem eulerChar_zero_iff_of_kodaira_zero_of_hasClass (hc : M.HasClass c)
    (hk : kodairaDimension E X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 ↔ IsMinimalSurface E X ∧ firstBettiNumber X ≠ 0 := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  change eulerChar X = 0 ↔ _
  constructor
  · intro he
    refine ⟨isMinimalSurface_of_canonicalOrder_pos M.finrank
      (M.canonicalOrder_pos_of_euler_zero_of_hasClass hc he hk),?_⟩
    intro hz
    have h : 2 ≤ eulerChar X := two_le_eulerChar_of_firstBettiNumber_zero M.finrank hz
    omega
  · rintro ⟨hm,hb⟩
    rw [M.eulerChar_eq_steps_of_kodaira_zero_of_hasClass hc hk hb,
      M.minimal_iff_steps_eq_zero.mp hm,Nat.cast_zero]

end ComplexGeometry.MinimalModel
