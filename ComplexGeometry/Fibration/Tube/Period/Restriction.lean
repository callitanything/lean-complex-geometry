module

import ComplexGeometry.Fibration.Tube.Comparison.TubeHolomorphicSections
import ComplexGeometry.Sheaf.Coefficient.Map.LocalCoefficientScalar
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass
public import ComplexGeometry.Sheaf.Coefficient.Map.LocalIntegralMap
public import ComplexGeometry.Fibration.Tube.Integral.IntegralTubeRestrict

/-!
# A relation of periods in the direct image gives a cohomological relation on smaller tubes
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
  [T2Space X] {U V W : Opens B} {b : B}
  [ParacompactSpace ↥(Opens.comap (⟨p, hp.continuous⟩ : C(X, B)) U)]

attribute [local instance] push_leftExact push_additive enough has_ext

set_option backward.isDefEq.respectTransparency false in
theorem exists_tube_period (hb : b ∈ U) (τ : ℂ)
    (x y : integralTubeClasses (⟨p, hp.continuous⟩ : C(X, B)) U)
    (he : (show HolomorphicFunction ℂ U from ⟨fun _ ↦ τ, contMDiff_const⟩) •
        localIntegralToHolomorphic hp U (integralTubeEdge _ U x) =
      localIntegralToHolomorphic hp U (integralTubeEdge _ U y)) :
    ∃ V : Opens B, V ≤ U ∧ b ∈ V ∧
      ∀ {W : Opens B} (i : W ≤ U), W ≤ V →
        τ • integralHolomorphicClass E ↥(Opens.comap (⟨p, hp.continuous⟩ : C(X, B)) W) 1
            (integralTubeRestrict _ i x) =
          integralHolomorphicClass E ↥(Opens.comap (⟨p, hp.continuous⟩ : C(X, B)) W) 1
            (integralTubeRestrict _ i y) := by
  let c : ℤ →+ ℂ := (Int.castRingHom ℂ).toAddMonoidHom
  have he' : localCoefficientSection hp (τ • c) U
        (constantTubeEdge _ (injectiveResolution (GX (TopCat.of X) ℤ)) U x) =
      localCoefficientSection hp c U
        (constantTubeEdge _ (injectiveResolution (GX (TopCat.of X) ℤ)) U y) := by
    rw [localCoefficientSection_smul]
    exact he
  obtain ⟨V, hVU, hbV, hV⟩ := exists_tube_holomorphicSections hp (τ • c) c hb x y he'
  refine ⟨V, hVU, hbV, ?_⟩
  intro W i hWV
  have hh := hV i hWV
  change constantHolomorphicClass E _ (τ • c) 1 (integralTubeRestrict _ i x) =
    constantHolomorphicClass E _ c 1 (integralTubeRestrict _ i y) at hh
  rw [constantHolomorphicClass_smul] at hh
  exact hh

end ComplexGeometry
