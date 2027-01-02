module

import ComplexGeometry.LineBundle.Euler.LineEulerPullback
import ComplexGeometry.LineBundle.Euler.TensorAdditivity
public import TauCeti.AlgebraicTopology.Cohomology.Point
public import ComplexGeometry.LineBundle.Chern.Comparison
public import ComplexGeometry.LineBundle.Euler.LineEulerClass
public import ComplexGeometry.Topology.Cohomology.Linear.AbelianGroups
import ComplexGeometry.Topology.Cohomology.Linear.CohomologyLinearMap

/-!
# Comparison of integral line classes with an undetermined integer coefficient
-/

@[expose] public noncomputable section

open CategoryTheory Bundle TauCeti TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry.LineCocycle

open Singular

variable {E F ι κ : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [ParacompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [T2Space N] [ParacompactSpace N]
  (L : LineCocycle E M ι) (K : LineCocycle E M κ)

def chernDifference (m : ℤ) :
    (TopCat.of M).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2 :=
  integralEvaluationEquiv M 2 L.firstChernLift - m • L.eulerClass

theorem chernDifference_tensor (m : ℤ) :
    (L.tensor K).chernDifference m = L.chernDifference m + K.chernDifference m := by
  unfold chernDifference
  rw [firstChernLift_tensor, map_add, eulerClass_tensor, zsmul_add]
  abel

variable {f : N → M} (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ f)

theorem chernDifference_pullback (m : ℤ) :
    (L.pullback hf).chernDifference m =
      TopCat.singularCohomologyMap (TopCat.ofHom (⟨f, hf.continuous⟩ : C(N, M))) 2
        (L.chernDifference m) := by
  rw [chernDifference, chernDifference, map_sub, map_zsmul, eulerClass_pullback,
    firstChernLift_pullback, integralEvaluationEquiv_pullback]

theorem chernDifference_const (x : M) (m : ℤ) :
    (L.pullback (contMDiff_const (c := x) (I := 𝓘(ℂ,F)) (M := N))).chernDifference m = 0 := by
  rw [chernDifference_pullback, TopCat.singularCohomologyMap_eq_zero_of_nullhomotopic
    (by exact ⟨x, ContinuousMap.Homotopic.refl _⟩) (by decide : 2 ≠ 0)]
  rfl

end ComplexGeometry.LineCocycle
