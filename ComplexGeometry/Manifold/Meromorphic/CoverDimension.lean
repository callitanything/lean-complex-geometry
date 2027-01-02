module

import ComplexGeometry.Manifold.Meromorphic.SheetPolynomial
public import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
public import ComplexGeometry.Manifold.Meromorphic.Pullback
import ComplexGeometry.Manifold.Covering.FiniteCover
import ComplexGeometry.Manifold.Meromorphic.Field

/-!
# Invariance of algebraic dimension under a finite unramified cover
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Algebra

variable {E : Type*} {M N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ,E) ∞ N] {p : M → N}
  {d : ℕ}
  [ConnectedSpace M] [ConnectedSpace N]
  (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p)

theorem HasLocalSheets.isIntegral_meromorphicPullback (hs : HasLocalSheets E p d)
    (h : Surjective p) :
    (meromorphicFunctions.pullback hp.contMDiff h).toRingHom.IsIntegral := by
  intro u
  obtain ⟨P, hm, _, he⟩ := meromorphicFunctions.exists_monic_eval₂_pullback hp hs u h
  exact ⟨P, hm, he⟩

include hp in
theorem HasLocalSheets.algebraicDimension_eq (hs : HasLocalSheets E p d) (h : Surjective p) :
    algebraicDimension E M = algebraicDimension E N := by
  let F := meromorphicFunctions.pullback hp.contMDiff h
  let := F.toRingHom.toAlgebra
  have : IsScalarTower ℂ (meromorphicFunctions E N) (meromorphicFunctions E M) :=
    .of_algebraMap_eq fun c ↦ (F.commutes c).symm
  have : Algebra.IsIntegral (meromorphicFunctions E N) (meromorphicFunctions E M) :=
    ⟨hs.isIntegral_meromorphicPullback hp h⟩
  have he := trdeg_add_eq (A := meromorphicFunctions E M) ℂ (meromorphicFunctions E N)
  have hz : trdeg (meromorphicFunctions E N) (meromorphicFunctions E M) = 0 :=
    trdeg_eq_zero_iff.mpr Algebra.IsIntegral.isAlgebraic
  rw [hz, add_zero] at he
  exact he.symm

include hp in
/-- A local biholomorphism from a compact connected manifold preserves
algebraic dimension. No deck group or chosen section is needed. -/
theorem algebraicDimension_eq_of_compact_localDiffeomorph [CompactSpace M] [T2Space M]
    [T2Space N] : algebraicDimension E M = algebraicDimension E N := by
  obtain ⟨d, _, h⟩ := exists_finite_local_sheets hp
  exact HasLocalSheets.algebraicDimension_eq hp (d := d) h
    (surjective_of_compact_localDiffeomorph hp)

end ComplexGeometry
