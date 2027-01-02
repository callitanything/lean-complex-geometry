module

import ComplexGeometry.Manifold.OneForm.Holomorphic.Identity
import ComplexGeometry.Manifold.Meromorphic.FractionIdentity
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Manifold.OneForm.Holomorphic.Coordinates
import ComplexGeometry.Manifold.Germ.AnalyticChart
import ComplexGeometry.Manifold.Germ.GermPersistence

/-!
# The meromorphic ratio of pointwise dependent one-forms
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.holomorphicOneForms

open Module holomorphicGerms MeromorphicFunction

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [ConnectedSpace X]
  {α β : holomorphicOneForms E X}

variable (hα : α ≠ 0)
  (h : ∀ (x : X) (v w : E), β.val x v * α.val x w = β.val x w * α.val x v)

include hα h

/-- Quotients computed in different tangent directions agree as germs.
A direction with nonzero denominator germ exists even at a zero of `α`. -/
theorem exists_meromorphic_ratio :
    ∃ u : meromorphicFunctions E X, ∀ (x : X) (v : E),
      toFraction E x (ofFun (contMDiffAt_apply β (mem_chart_source E x) v)) =
        u.val x * toFraction E x (ofFun (contMDiffAt_apply α (mem_chart_source E x) v)) := by
  choose v hv using exists_nonzero_coeff hα
  let f (x y : X) := chartCovector β.val x y (v x)
  let g (x y : X) := chartCovector α.val x y (v x)
  have hf (x : X) : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (f x) x :=
    contMDiffAt_apply _ (mem_chart_source E x) _
  have hg (x : X) : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (g x) x :=
    contMDiffAt_apply _ (mem_chart_source E x) _
  let u (x : X) := toFraction E x (ofFun (hf x)) / toFraction E x (ofFun (hg x))
  have hu (x : X) : RepresentsAt E u (f x) (g x) x := ⟨hf x,hg x,hv x,rfl⟩
  have hm : u ∈ meromorphicFunctions E X := by
    intro x
    refine ⟨f x,g x,?_⟩
    filter_upwards [eventually_contMDiffAt_scalar (hf x),
      eventually_ne_zero_ofFun (hg x) (hv x)] with y hf' hy
    obtain ⟨hg',hn⟩ := hy
    apply ((hu y).iff_cross hf' hg' hn).mpr
    filter_upwards with z
    exact h z (tangentCoordChange 𝓘(ℂ,E) y z z (v y))
      (tangentCoordChange 𝓘(ℂ,E) x z z (v x))
  refine ⟨⟨u,hm⟩,fun x w ↦ ?_⟩
  let A := contMDiffAt_apply α (mem_chart_source E x) w
  let B := contMDiffAt_apply β (mem_chart_source E x) w
  change toFraction E x (ofFun B) = u x * toFraction E x (ofFun A)
  unfold u
  rw [div_mul_eq_mul_div,
    eq_div_iff (toFraction_eq_zero_iff.not.mpr (hv x)), ← map_mul, ← map_mul]
  apply congrArg (toFraction E x)
  apply (ofFun_eq_iff (B.mul (hg x)) ((hf x).mul A)).mpr
  filter_upwards with y
  exact h y (tangentCoordChange 𝓘(ℂ,E) x y y w) (tangentCoordChange 𝓘(ℂ,E) x y y (v x))

theorem exists_smul_of_cross (ha : algebraicDimension E X = 0) : ∃ c : ℂ, c • α = β := by
  obtain ⟨u,hu⟩ := exists_meromorphic_ratio hα h
  obtain ⟨c,hc⟩ := (algebraicDimension_eq_zero_iff E X).mp ha u
  refine ⟨c,Subtype.ext (funext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_)⟩
  have he := hu x v
  rw [← hc] at he
  change _ = algebraMap ℂ (meromorphicGerms E x) c * _ at he
  rw [← (toFraction E x).commutes, ← map_mul, injective_toFraction.eq_iff] at he
  have hh := congrArg value he
  rw [map_mul, value_ofFun, value_ofFun, AlgHom.commutes, chartCovector_self,
    chartCovector_self] at hh
  exact hh.symm

end ComplexGeometry.holomorphicOneForms
