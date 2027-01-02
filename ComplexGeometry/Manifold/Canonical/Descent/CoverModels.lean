module

import ComplexGeometry.LineBundle.Canonical.Invariants
import ComplexGeometry.Manifold.Canonical.Growth.ComparisonMultiples
import ComplexGeometry.Manifold.Chart.RechartEquiv
import ComplexGeometry.Manifold.Canonical.Descent.CoverInvariance
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Kodaira dimension for unramified maps with different model spaces
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module SurfaceIndex

variable {E F : Type} {X Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace F Y]
  [T2Space X] [T2Space Y]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ,F) ∞ Y]
  [CompactSpace X] [CompactSpace Y] [ConnectedSpace X] [ConnectedSpace Y]

theorem kodairaDimension_diffeomorph (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ Y) :
    kodairaDimension E X = kodairaDimension F Y := by
  apply kodairaDimension_eq_of_plurigenus_eq_multiples (by decide : 0 < 1) (by decide : 0 < 1)
  exact fun n ↦ plurigenus_diffeomorph φ (1 * n)

omit [CompactSpace Y] in
/-- Use one tangent map to identify the two models, then return to
the given charts by invariance under a biholomorphism. -/
theorem kodairaDimension_of_localDiffeomorph_models {p : X → Y}
    (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p) :
    kodairaDimension E X = kodairaDimension F Y := by
  obtain ⟨x⟩ := ‹ConnectedSpace X›.toNonempty
  let L : E ≃L[ℂ] F := (hp x).mfderivToContinuousLinearEquiv (by simp)
  let := rechart L X
  let := rechart_isManifold (X := X) L
  let φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ X := rechartEquiv L X
  have h : IsLocalDiffeomorph 𝓘(ℂ,F) 𝓘(ℂ,F) ∞ (p ∘ φ.symm) :=
    fun a ↦ (φ.symm.isLocalDiffeomorph a).comp _ _ (hp (φ.symm a))
  exact (kodairaDimension_diffeomorph φ).trans
    (kodairaDimension_eq_of_compact_localDiffeomorph h)

end ComplexGeometry
