module

import ComplexGeometry.Surface.AlgebraicDimension.One.Recognition
import ComplexGeometry.Surface.AlgebraicDimension.Zero.ExcludedFibrations
import ComplexGeometry.Surface.Bielliptic.Presentation.Dimension
import ComplexGeometry.Surface.MinimalModel.Torsion
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.Kodaira.Basic
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Surface.AlgebraicDimension.DimensionBounds
import ComplexGeometry.Surface.Kodaira.Order

/-!
# Dimension restrictions for the named surface classes
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

theorem IsEnriquesSurface.kodairaDimension_eq_zero (h : IsEnriquesSurface E M) :
    kodairaDimension E M = 0 := by
  have := h.1.compact
  have := h.1.connected
  have := h.1.hausdorff
  exact kodairaDimension_eq_zero_of_torsion E M (show 0 < canonicalOrder E M by rw [h.2.2]; decide)
    ((mem_trivialDegrees_iff_order_dvd E M _).mpr (dvd_refl _))

omit [FiniteDimensional ℂ E] in
theorem IsKodairaSurface.kodairaDimension_eq_zero (h : IsKodairaSurface E M) :
    kodairaDimension E M = 0 :=
  h.elim IsPrimaryKodairaSurface.kodairaDimension_eq_zero
    IsSecondaryKodairaSurface.kodairaDimension_eq_zero

theorem IsComplexTorus.kodairaDimension_eq_zero [T2Space M] (h : IsComplexTorus E M) :
    kodairaDimension E M = 0 :=
  h.hasTorusCover.kodairaDimension_eq_zero

variable [ConnectedSpace M]

theorem IsBiellipticSurface.algebraicDimension_eq_two (h : IsBiellipticSurface E M) :
    algebraicDimension E M = 2 := by
  rcases h.1.algebraicDimension_cases with he | he | he
  · exfalso
    simpa [he] using h.one_lt_algebraicDimension
  · exact (h.one_lt_algebraicDimension.ne he.symm).elim
  · exact he

/-- Algebraic dimension one would put an Enriques surface in the K3
row by its first Betti number, contrary to its canonical order. -/
theorem IsEnriquesSurface.algebraicDimension_ne_one (h : IsEnriquesSurface E M) :
    algebraicDimension E M ≠ 1 := by
  intro ha
  have := h.1.compact
  have := h.1.hausdorff
  have hm := isMinimalSurface_of_canonicalOrder_pos h.1.dimension
    (show 0 < canonicalOrder E M by rw [h.2.2]; decide)
  have hK := (hm.recognition_of_algebraicDimension_one ha).2.2.1.mpr
    ⟨h.kodairaDimension_eq_zero,h.2.1⟩
  have := hK.2.1.symm.trans h.2.2
  norm_num at this

theorem IsKodairaSurface.algebraicDimension_pos (h : IsKodairaSurface E M) :
    0 < algebraicDimension E M :=
  pos_of_ne_zero (fun he ↦ not_isKodairaSurface_of_algebraicDimension_zero he h)

theorem IsEllipticSurface.algebraicDimension_pos (h : IsEllipticSurface E M) :
    0 < algebraicDimension E M :=
  pos_of_ne_zero (fun he ↦ not_isEllipticSurface_of_algebraicDimension_zero he h)

theorem IsProperlyEllipticSurface.algebraicDimension_cases (h : IsProperlyEllipticSurface E M) :
    algebraicDimension E M = 1 ∨ algebraicDimension E M = 2 :=
  h.1.1.algebraicDimension_cases.resolve_left h.1.algebraicDimension_pos.ne'

end ComplexGeometry
