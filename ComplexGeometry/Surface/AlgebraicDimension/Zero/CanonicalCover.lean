module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.TorusDescent
import ComplexGeometry.Manifold.Meromorphic.CoverDimension
import ComplexGeometry.Manifold.Canonical.Cover.CyclicCover
import ComplexGeometry.Surface.MinimalModel.Torsion
import ComplexGeometry.Sheaf.Finite.Cover.CompactCoverTrace
import ComplexGeometry.Surface.Kodaira.Secondary.CoverBettiExclusions
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Surface.Bielliptic.Presentation.Dimension

/-!
# The cyclic canonical cover in algebraic dimension zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X]

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem irregularity_le_of_compact_localDiffeomorph {Y : Type}
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
    [T2Space Y] [CompactSpace Y] [Nonempty Y] {p : Y → X}
    (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p) :
    finrank ℂ (holomorphicCohomology E X 1) ≤ finrank ℂ (holomorphicCohomology E Y 1) := by
  let : FiniteDimensional ℂ (holomorphicCohomology E Y 1) :=
    (isCoherent_structureSheaf (E := E) (M := Y)).finiteDimensional_cohomology 1
  exact LinearMap.finrank_le_finrank_of_injective
    (injective_holomorphicFirstPullback_of_compact_localDiffeomorph hp)

variable [CompactSpace X] (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)

include d ha in
/-- The cover of exact canonical degree is again a minimal surface of
algebraic dimension zero. Its irregularity and first Betti number bound
the corresponding invariants of the base from above. -/
theorem exists_canonical_cover_of_algebraicDimension_zero (ht : 0 < canonicalOrder E X) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
      IsCompactComplexSurface E Y ∧ IsMinimalSurface E Y ∧
      IsCoveringMap p ∧ Surjective p ∧ IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧
      (∀ x, Nat.card {y : Y // p y = x} = canonicalOrder E X) ∧ IsCyclic (deck p) ∧
      canonicalOrder E Y = 1 ∧ algebraicDimension E Y = 0 ∧
      firstBettiNumber X ≤ firstBettiNumber Y ∧
      finrank ℂ (holomorphicCohomology E X 1) ≤ finrank ℂ (holomorphicCohomology E Y 1) ∧
      (IsComplexTorus E Y ↔ IsComplexTorus E X) := by
  obtain ⟨Y,t,c,m,p,hT,hC,hY,hcov,hs,hp,ho,hcard,hcyc,_⟩ := exists_cyclic_canonical_cover E X ht
  refine ⟨Y,t,c,m,hY,p,⟨m,hT,hC,hY,d⟩,isMinimalSurface_of_canonicalOrder_pos d ?_,
    hcov,hs,hp,hcard,hcyc,ho,(algebraicDimension_eq_of_compact_localDiffeomorph hp).trans ha,
    firstBettiNumber_le_of_compact_localDiffeomorph hp,
    irregularity_le_of_compact_localDiffeomorph hp,
    isComplexTorus_iff_of_cover_of_algebraicDimension_le_one d (by simp [ha]) hp⟩
  rw [ho]
  exact Nat.one_pos

end ComplexGeometry
