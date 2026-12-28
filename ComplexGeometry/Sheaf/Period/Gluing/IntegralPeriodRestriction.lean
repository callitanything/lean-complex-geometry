module

public import ComplexGeometry.Sheaf.Coefficient.Map.LocalIntegralMap

/-!
# Restricting and scaling a constant relation between integral periods
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

variable {E : Type*} {X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {U V W : Opens B}

theorem localIntegralToHolomorphic_period_restrict (i : W ≤ V) (n : ℕ) (τ : ℂ)
    (s t : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) V)
    (hτ : (show HolomorphicFunction ℂ V from ⟨fun _ ↦ τ, contMDiff_const⟩) •
      localIntegralToHolomorphic hp V s = localIntegralToHolomorphic hp V t) :
    (show HolomorphicFunction ℂ W from ⟨fun _ ↦ τ, contMDiff_const⟩) •
        localIntegralToHolomorphic hp W (n • integralFirstRestrict _ i s) =
      localIntegralToHolomorphic hp W (n • integralFirstRestrict _ i t) := by
  have hh := congrArg (HolomorphicModule.restrict (holomorphicFirstDirectImage hp) i) hτ
  rw [map_smulₛₗ] at hh
  have hc : holomorphicRestrict i (⟨fun _ ↦ τ, contMDiff_const⟩ : HolomorphicFunction ℂ V) =
      (⟨fun _ ↦ τ, contMDiff_const⟩ : HolomorphicFunction ℂ W) := by
    ext x
    rfl
  have hr : (show HolomorphicFunction ℂ W from ⟨fun _ ↦ τ, contMDiff_const⟩) •
      localIntegralToHolomorphic hp W (integralFirstRestrict _ i s) =
        localIntegralToHolomorphic hp W (integralFirstRestrict _ i t) := by
    simpa only [localIntegralToHolomorphic_restrict, hc] using hh
  rw [map_nsmul, map_nsmul, smul_comm, hr]

end ComplexGeometry
