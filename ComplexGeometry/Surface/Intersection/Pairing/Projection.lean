module

import ComplexGeometry.Surface.Intersection.RankOne.Homology
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.Pairing.ChernPairing

/-!
# Evaluating intersections on the pushforward of an integral cycle
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module Singular ANNS.AlgebraicTopology ANNS.Integral.SimplicialCochains

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable (d : finrank ℂ E = 2)
variable {ι κ : Type*}

theorem intersectionNumber_eq_eval_firstChern (L : LineCocycle E M ι) (K : LineCocycle E M κ) :
    L.intersectionNumber d K =
      evalSingular M ℤ 2 L.firstChern (surfaceIntegralDuality M d K.firstChern) := by
  rw [intersectionNumber_eq_surfacePairing]
  change surfacePairing M d
    (surfaceDuality M d (integralEvaluationEquiv M 2 L.firstChernLift)) _ = _
  rw [surfacePairing_dual,singularKronecker_integralEvaluationEquiv]
  exact L.kronecker_firstChernLift _

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {p : Y → M}

/-- A line bundle representing the pushed forward class suffices for every test bundle. -/
theorem exists_intersectionNumber_pushforward (h₂ : Subsingleton (holomorphicCohomology E M 2))
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p) (P : LineCocycle E Y κ) :
    ∃ A : LineCocycle E M M, ∀ (I : Type*) (L : LineCocycle E M I),
      (L.pullback hp).intersectionNumber d P = L.intersectionNumber d A := by
  obtain ⟨A,hA⟩ := surjective_surfaceIntegralDuality_firstChern d h₂
    (IntegralHomology.map (⟨p,hp.continuous⟩ : C(Y,M)) 2 (surfaceIntegralDuality Y d P.firstChern))
  refine ⟨A,fun _ L ↦ ?_⟩
  dsimp only at hA
  rw [intersectionNumber_eq_eval_firstChern,intersectionNumber_eq_eval_firstChern,
    L.eval_firstChern_pullback hp,hA]

end ComplexGeometry.LineCocycle
