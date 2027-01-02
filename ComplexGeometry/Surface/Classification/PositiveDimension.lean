module

public import ComplexGeometry.Surface.Classification.GeneralType
import ComplexGeometry.Surface.Classification.PolynomialGrowth
import ComplexGeometry.Surface.AlgebraicDimension.DimensionBounds
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import ComplexGeometry.Surface.MinimalModel.Invariants
import ComplexGeometry.Fibration.Canonical.CanonicalEffectivity
import ComplexGeometry.Surface.Classification.CanonicalPencil
import ComplexGeometry.Surface.Classification.PositiveGrowth
import ComplexGeometry.Surface.Classification.ProperlyElliptic
import ComplexGeometry.Surface.MinimalModel.GeneralType

/-!
# The two classes of positive Kodaira dimension
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

/-- The two positive rows of BHPV VI.1.1, for any compact complex surface. -/
theorem IsCompactComplexSurface.classification_of_kodairaDimension_pos
    (h : IsCompactComplexSurface E M) (hk : 0 < kodairaDimension E M) :
    IsProperlyEllipticSurface E M ∨ IsSurfaceOfGeneralType E M := by
  have := h.compact
  have := h.hausdorff
  rcases kodairaDimension_one_or_two_of_pos h.dimension hk with he | he
  · exact Or.inl (h.isProperlyEllipticSurface_of_kodairaDimension_one he)
  · exact Or.inr ⟨h,he⟩

omit [FiniteDimensional ℂ E] in
theorem IsProperlyEllipticSurface.not_generalType (h : IsProperlyEllipticSurface E M) :
    ¬ IsSurfaceOfGeneralType E M := by
  intro hg
  have he := h.2.symm.trans hg.2
  norm_num at he

theorem IsSurfaceOfGeneralType.algebraicDimension_eq_two (h : IsSurfaceOfGeneralType E M)
    [ConnectedSpace M] : algebraicDimension E M = 2 :=
  h.1.algebraicDimension_eq_two_of_kodairaDimension h.2

variable [CompactSpace M] [T2Space M] [ConnectedSpace M]

theorem isSurfaceOfGeneralType_iff_quadratic_growth (d : finrank ℂ E = 2) :
    IsSurfaceOfGeneralType E M ↔
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ m : ℕ in atTop,
        a * (m : ℝ) ^ 2 < plurigenus E M m ∧ (plurigenus E M m : ℝ) < b * (m : ℝ) ^ 2 := by
  have hS : IsCompactComplexSurface E M :=
    ⟨inferInstance,inferInstance,inferInstance,inferInstance,d⟩
  rw [hS.isSurfaceOfGeneralType_iff]
  simpa only [Nat.cast_ofNat] using
    (kodairaDimension_eq_iff_strict_growth_of_surface (M := M) d (k := 2) (by decide))

/-- The square here is that of the minimal model, even when the
original canonical square is negative. -/
theorem MinimalModel.isSurfaceOfGeneralType_iff_pos (P : MinimalModel E M)
    (hn : kodairaDimension E M ≠ ⊥) :
    IsSurfaceOfGeneralType E M ↔ 0 < canonicalSquare P.Space P.finrank := by
  have hS : IsCompactComplexSurface E M :=
    ⟨inferInstance,inferInstance,inferInstance,inferInstance,P.finrank⟩
  rw [hS.isSurfaceOfGeneralType_iff, P.kodairaDimension_eq]
  exact P.minimal.kodairaDimension_eq_two_iff (P.kodairaDimension_eq ▸ hn)

theorem MinimalModel.isProperlyEllipticSurface_iff_zero (P : MinimalModel E M)
    (hp : 0 < kodairaDimension E M) :
    IsProperlyEllipticSurface E M ↔ canonicalSquare P.Space P.finrank = 0 := by
  rw [← P.isProperlyEllipticSurface_iff, P.minimal.isProperlyEllipticSurface_iff,
    P.minimal.canonicalSquare_eq_zero_iff (kodairaDimension_nonneg_iff.mp
      (P.kodairaDimension_eq ▸ hp.le))]
  rcases kodairaDimension_one_or_two_of_pos P.finrank hp with h | h <;>
    rw [← P.kodairaDimension_eq, h] <;> norm_num

end ComplexGeometry
