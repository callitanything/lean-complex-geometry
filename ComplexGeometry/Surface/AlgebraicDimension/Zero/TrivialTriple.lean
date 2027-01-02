module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.TripleCoverBetti
import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
import ComplexGeometry.Surface.MinimalModel.Torsion
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.Exceptional.Basic
public import Mathlib.Topology.Covering.Deck
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Section.Compact

/-!
# The triple cover test with trivial canonical bundle
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- If the structure sheaf has nonzero Euler characteristic, one
connected triple cover still has trivial canonical bundle and exhibits
a failure of one of the three cohomological bounds. -/
theorem exists_triple_cover_of_trivial_canonical
    (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    (ho : canonicalOrder E X = 1) (hb : 0 < firstBettiNumber X)
    (he : structureEulerChar E X ≠ 0) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
      IsCompactComplexSurface E Y ∧ IsMinimalSurface E Y ∧
      IsCoveringMap p ∧ Surjective p ∧ IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧
      (∀ x, Nat.card {y : Y // p y = x} = 3) ∧ IsCyclic (deck p) ∧
      algebraicDimension E Y = 0 ∧ canonicalOrder E Y = 1 ∧
      firstBettiNumber X ≤ firstBettiNumber Y ∧
      ((∃ i, 3 ≤ i ∧ Nontrivial (holomorphicCohomology E Y i)) ∨
       finrank ℂ (holomorphicCohomology E Y 2) ≠ 1 ∨
       firstBettiNumber Y + 1 < ((2 * finrank ℂ (holomorphicCohomology E Y 1) : ℕ) : ℕ∞)) := by
  obtain ⟨Y,t,c,m,k,p,hY,hc,hs,hp,hn,hcy,haY,hbY,_,_,h⟩ :=
    exists_triple_cover_betti_obstruction d ha hb he
  let : CompactSpace Y := hY.compact
  let : T2Space Y := hY.hausdorff
  have hy := canonicalOrder_dvd_of_localDiffeomorph hp
  rw [ho] at hy
  have hoY := Nat.eq_one_of_dvd_one hy
  have ht : (canonicalLine E Y).IsTrivial := by
    rwa [isTrivial_iff_orderOf_eq_one, orderOf_canonicalLine]
  refine ⟨Y,t,c,m,k,p,hY,isMinimalSurface_of_canonicalOrder_pos d (by omega),
    hc,hs,hp,hn,hcy,haY,hoY,hbY,?_⟩
  rw [ht.finrank_eq_one] at h
  exact h.imp_right (Or.imp_left fun hlt ↦ hlt.ne')

end ComplexGeometry
