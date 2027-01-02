module

import ComplexGeometry.Surface.Intersection.EllipticPencil
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Fibration.Canonical.CanonicalEffectivity
import ComplexGeometry.Surface.MinimalModel.CanonicalDegrees
import ComplexGeometry.Manifold.Canonical.Ring.PlurigenusPeriod

/-!
# The moving pencil in Kodaira dimension one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable (hm : IsMinimalSurface E M)

include hm

/-- A single pluricanonical system of dimension at least one suffices.
Its projective dimension need not be exactly one. -/
theorem IsMinimalSurface.isEllipticSurface_of_plurigenus
    (hz : canonicalSquare M hm.dimension = 0) {m : ℕ} (hr : 1 < plurigenus E M m) :
    IsEllipticSurface E M := by
  have hp : 0 < m := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hr
  have hk : 0 < kodairaDimension E M := (kodairaDimension_pos_iff E M).mpr ⟨m, hp, hr⟩
  have hn := kodairaDimension_nonneg_iff.mp hk.le
  have hK := hm.canonical_isNefOnCurves hn
  unfold canonicalSquare at hz
  refine isEllipticSurface_of_isotropic_system hm.dimension hK ?_ (hK.power m) ?_ hr
  · rw [intersectionNumber_power_right, hz, mul_zero]
  · rw [intersectionNumber_power_left, intersectionNumber_power_right, hz, mul_zero, mul_zero]

/-- BHPV VI §4, p. 255. Algebraic dimension, projectivity and a choice
of a pluricanonical system are not needed as inputs. -/
theorem IsMinimalSurface.isProperlyEllipticSurface_of_kodairaDimension_one
    (hk : kodairaDimension E M = 1) : IsProperlyEllipticSurface E M := by
  have hpos : 0 < kodairaDimension E M := by simp [hk]
  obtain ⟨m, _, hr⟩ := (kodairaDimension_pos_iff E M).mp hpos
  have hz := hm.canonicalSquare_eq_zero_of_kodairaDimension_lt_two
    (kodairaDimension_nonneg_iff.mp hpos.le) (by simp [hk])
  exact ⟨hm.isEllipticSurface_of_plurigenus hz hr, hk⟩

theorem IsMinimalSurface.isProperlyEllipticSurface_iff :
    IsProperlyEllipticSurface E M ↔ kodairaDimension E M = 1 :=
  ⟨And.right, hm.isProperlyEllipticSurface_of_kodairaDimension_one⟩

end ComplexGeometry
