module

public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
public import ComplexGeometry.Surface.Exceptional.Basic
import ComplexGeometry.Fibration.Canonical.CanonicalEffectivity
import ComplexGeometry.LineBundle.Section.Compact
import ComplexGeometry.Surface.AlgebraicDimension.Zero.CanonicalAlternative
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.CoverObstruction
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.TorsionReduction

/-!
# The adjoint bundle in the two numerical cases of small irregularity
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module CategoryTheory Singular HolomorphicModule LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- The cases with geometric genus plus irregularity at most one only
need an upper bound in degree one for the canonical bundle, a nonzero
top class, and a top-degree test for one adjoint bundle. -/
theorem IsMinimalSurface.torsion_or_adjoint_obstruction
    (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 0)
    (hk : kodairaDimension E X ≠ ⊥)
    (hg : finrank ℂ (canonicalLine E X).sections + finrank ℂ (holomorphicCohomology E X 1) ≤ 1) :
    (canonicalLine E X).IsTorsion ∨
    finrank ℂ (holomorphicCohomology E X 1) < finrank ℂ ((canonicalLine E X).cohomology 1) ∨
    finrank ℂ ((canonicalLine E X).cohomology 2) = 0 ∨
    (∃ (ι : Type) (F : LineCocycle E X ι) (s : F.sections) (D : IsCompactDivisor s),
      D.IsNumericallyConnected hm.dimension ∧ F.intersectionNumber hm.dimension F = 0 ∧
      0 < finrank ℂ (((canonicalLine E X).tensor F).cohomology 2) ∧
      Subsingleton (((canonicalLine E X).tensor F).Hom (canonicalLine E X))) := by
  obtain ⟨m,hp,u,hu⟩ := kodairaDimension_ne_bot_iff_exists_section.mp hk
  by_cases hz : ∃ x, u.val x = 0
  case neg => exact .inl ⟨m,hp,u,not_exists.mp hz⟩
  right
  refine or_iff_not_imp_left.mpr fun h₁ ↦ or_iff_not_imp_left.mpr fun h₂ ↦ ?_
  obtain ⟨ι,F,s,D,_,hc,hF,hp',hz'⟩ :=
    hm.exists_adjoint_obstruction ha (Nat.pos_of_ne_zero h₂) (by omega) hp hu hz
  exact ⟨ι,F,s,D,hc,hF,hp',hz'⟩

theorem IsMinimalSurface.k3_or_adjoint_obstruction
    (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 0)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 0)
    (hg : finrank ℂ (canonicalLine E X).sections = 1) :
    IsK3Surface E X ∨
    finrank ℂ (holomorphicCohomology E X 1) < finrank ℂ ((canonicalLine E X).cohomology 1) ∨
    finrank ℂ ((canonicalLine E X).cohomology 2) = 0 ∨
    (∃ (ι : Type) (F : LineCocycle E X ι) (s : F.sections) (D : IsCompactDivisor s),
      D.IsNumericallyConnected hm.dimension ∧ F.intersectionNumber hm.dimension F = 0 ∧
      0 < finrank ℂ (((canonicalLine E X).tensor F).cohomology 2) ∧
      Subsingleton (((canonicalLine E X).tensor F).Hom (canonicalLine E X))) := by
  let := nontrivial_of_finrank_pos (by rw [hg]; exact Nat.one_pos :
    0 < finrank ℂ (canonicalLine E X).sections)
  obtain ⟨u,hu⟩ := exists_ne (0 : (canonicalLine E X).sections)
  have hk : kodairaDimension E X ≠ ⊥ := by
    refine kodairaDimension_ne_bot_iff_exists_section.mpr ⟨1,Nat.one_pos,?_⟩
    rw [Nat.cast_one, power_one]
    exact ⟨u,hu⟩
  refine (hm.torsion_or_adjoint_obstruction ha hk (by omega)).imp_left fun ht ↦ ?_
  exact (isK3Surface_iff E X).mpr
    ⟨⟨inferInstance,hm.hausdorff,inferInstance,inferInstance,hm.dimension⟩,
      ⟨u,ht.nowhere_zero hu⟩,hq⟩

end ComplexGeometry
