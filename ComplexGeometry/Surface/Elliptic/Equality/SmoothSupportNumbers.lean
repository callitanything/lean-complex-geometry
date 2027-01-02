module

import ComplexGeometry.Surface.Elliptic.Equality.TopologicalEuler
import ComplexGeometry.Surface.Elliptic.Discriminant.EulerSmoothSupport
import ComplexGeometry.Surface.Elliptic.Canonical.Square
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
public import TauCeti.Geometry.Manifold.Morse.CWModel

/-!
# Numerical consequences of smooth elliptic fiber supports
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open Module TauCeti

open scoped TauCeti.ComplexManifold

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)

include f

/-- Vanishing of the two Euler characteristics and the canonical square
requires no restriction on the multiplicities of smooth supports. -/
theorem numbers_of_smooth_supports (hm : IsRelativelyMinimal E p)
    (hs : ∀ b, IsSmoothHypersurface ℂ E (p ⁻¹' {b})) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    structureEulerChar E X = 0 ∧ canonicalSquare X f.dimension = 0 ∧ eulerChar X = 0 := by
  have hχ := (f.euler_eq_zero_iff_smooth_supports hm).mpr hs
  exact ⟨hχ,f.canonicalSquare_eq_zero hm,
    f.eulerChar_eq_zero_of_structureEulerChar_eq_zero hm hχ⟩

theorem exists_singular_support_of_eulerChar_ne_zero (hm : IsRelativelyMinimal E p)
    (he : letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
          eulerChar X ≠ 0) :
    ∃ b, ¬ IsSmoothHypersurface ℂ E (p ⁻¹' {b}) :=
  not_forall.mp fun hs ↦ he (f.numbers_of_smooth_supports hm hs).2.2

end ComplexGeometry.IsEllipticFibration
