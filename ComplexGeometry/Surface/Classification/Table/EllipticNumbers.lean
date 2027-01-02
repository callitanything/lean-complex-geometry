module

import ComplexGeometry.Surface.Elliptic.Equality.MinimalNumbers
import ComplexGeometry.Surface.Classification.Table.EulerCharacteristic
import ComplexGeometry.Surface.MinimalModel.Cohomology
public import ComplexGeometry.Surface.Classification.Table.Membership
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import ComplexGeometry.Surface.MinimalModel.Invariants
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Surface.MinimalModel.Square

/-!
# The Euler numbers of blowups of elliptic surfaces in the equality case
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.MinimalModel

open Module TauCeti

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X)

/-- The holomorphic Euler characteristic is birationally invariant. The
topological one on the source remembers each contraction. -/
theorem numbers_of_elliptic_model (h : IsEllipticSurface E M.Space)
    (hχ : structureEulerChar E X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    canonicalSquare X M.finrank = -(M.steps : ℤ) ∧ eulerChar X = (M.steps : ℤ) := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
  have he := h.eulerChar_eq_zero_of_structureEulerChar_eq_zero M.minimal
    (M.structureEulerChar_eq.symm.trans hχ)
  have hk := h.canonicalSquare_eq_zero M.minimal
  rw [M.canonicalSquare_eq] at hk
  have heuler := M.eulerChar_eq
  rw [topologicalEulerChar_eq_eulerChar X, topologicalEulerChar_eq_eulerChar M.Space] at heuler
  exact ⟨eq_neg_of_add_eq_zero_left hk,heuler.trans (by rw [he,zero_add])⟩

theorem numbers_of_properlyElliptic_class (h : M.HasClass .properlyElliptic)
    (hχ : structureEulerChar E X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    canonicalSquare X M.finrank = -(M.steps : ℤ) ∧ eulerChar X = (M.steps : ℤ) := by
  have hh : IsProperlyEllipticSurface E M.Space := h
  exact M.numbers_of_elliptic_model hh.1 hχ

end ComplexGeometry.MinimalModel
