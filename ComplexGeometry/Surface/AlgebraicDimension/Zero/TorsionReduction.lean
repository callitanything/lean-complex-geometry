module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.CanonicalCover
import ComplexGeometry.Surface.AlgebraicDimension.Zero.CanonicalAlternative
import ComplexGeometry.LineBundle.Section.Compact
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Fibration.Canonical.CanonicalEffectivity
import ComplexGeometry.LineBundle.Picard.Order

/-!
# Two reductions to trivial canonical order or top-degree comparison
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsMinimalSurface

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 0)
  (hle : finrank ℂ (canonicalLine E X).sections + finrank ℂ ((canonicalLine E X).cohomology 1) ≤
    finrank ℂ ((canonicalLine E X).cohomology 2))

include hm ha hle

theorem k3_or_top_degree_discrepancy
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 0)
    (hg : 0 < finrank ℂ (canonicalLine E X).sections) :
    IsK3Surface E X ∨
      ∃ (μ : Type) (A : LineCocycle E X μ),
        finrank ℂ (A.Hom (canonicalLine E X)) < finrank ℂ (A.cohomology 2) := by
  have := Module.nontrivial_of_finrank_pos hg
  obtain ⟨u,hu⟩ := exists_ne (0 : (canonicalLine E X).sections)
  have hk : kodairaDimension E X ≠ ⊥ := by
    refine kodairaDimension_ne_bot_iff_exists_section.mpr ⟨1,Nat.one_pos,?_⟩
    rw [Nat.cast_one, power_one]
    exact ⟨u,hu⟩
  rcases hm.torsion_or_top_degree_discrepancy ha (by omega) hle hk with ht | h
  · exact .inl ((isK3Surface_iff E X).mpr
      ⟨⟨inferInstance,hm.hausdorff,inferInstance,inferInstance,hm.dimension⟩,
        ⟨u,ht.nowhere_zero hu⟩,hq⟩)
  exact .inr h

/-- With first Betti number one and no canonical section, the remaining
torsion case gives a connected cyclic cover of degree greater than one.
Its canonical bundle is trivial but neither the K3 nor the torus
condition holds. No duality or classification is assumed. -/
theorem classVII_or_cyclic_cover_or_top_degree_discrepancy
    (h₂ : 0 < finrank ℂ ((canonicalLine E X).cohomology 2))
    (hb : firstBettiNumber X = 1) (hg : finrank ℂ (canonicalLine E X).sections = 0) :
    IsClassVII E X ∨
    (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
        (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
        IsCompactComplexSurface E Y ∧ IsMinimalSurface E Y ∧ IsCoveringMap p ∧
        Surjective p ∧ IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧ IsCyclic (deck p) ∧
        1 < canonicalOrder E X ∧ (∀ x, Nat.card {y : Y // p y = x} = canonicalOrder E X) ∧
        algebraicDimension E Y = 0 ∧ canonicalOrder E Y = 1 ∧
        0 < firstBettiNumber Y ∧ ¬ IsK3Surface E Y ∧ ¬ IsComplexTorus E Y) ∨
    ∃ (μ : Type) (A : LineCocycle E X μ),
      finrank ℂ (A.Hom (canonicalLine E X)) < finrank ℂ (A.cohomology 2) := by
  by_cases hk : kodairaDimension E X = ⊥
  · exact .inl ⟨⟨inferInstance,hm.hausdorff,inferInstance,inferInstance,hm.dimension⟩,hk,hb⟩
  right
  rcases hm.torsion_or_top_degree_discrepancy ha h₂ hle hk with ht | h
  · have hn := (isTorsion_canonicalLine_iff E X).mp ht
    have h1 : canonicalOrder E X ≠ 1 := by
      intro he
      have hK : (canonicalLine E X).IsTrivial := by
        rwa [isTrivial_iff_orderOf_eq_one, orderOf_canonicalLine]
      exact zero_ne_one (hg.symm.trans hK.finrank_eq_one)
    obtain ⟨Y,t,c,m,hY,p,hS,hM,hp,hs,hl,hc,hcy,ho,ha',hb',_,hT⟩ :=
      exists_canonical_cover_of_algebraicDimension_zero hm.dimension ha hn
    have hpos : 0 < firstBettiNumber Y :=
      lt_of_lt_of_le (by rw [hb]; exact zero_lt_one) hb'
    exact .inl ⟨Y,t,c,m,hY,p,hS,hM,hp,hs,hl,hcy,by omega,hc,ha',ho,hpos,
      fun h ↦ hpos.ne' h.firstBettiNumber_eq_zero,
      fun h ↦ h1 (hT.mp h).canonicalOrder_eq_one⟩
  exact .inr h

end ComplexGeometry.IsMinimalSurface
